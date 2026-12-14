"""Continues a training run on Hugging Face Jobs (two H200s): the launcher and the job it starts.

`python competition/hf_job.py launch ...` uploads this folder and the files the image needs to a private bucket and
starts the job; inside the job, `python hf_job.py job ...` repeats modal_image.py's image build and training run.
Needs HF_TOKEN (create jobs, write repositories) and huggingface_hub >= 2.0. The checkpoint to resume from must
already be in the bucket under runs/<run>/checkpoint-<n>.
"""
# ruff: noqa: T201

import argparse
import json
import os
import signal
import subprocess
import sys
import threading
import time
import urllib.request
from pathlib import Path

from huggingface_hub import HfApi

ROOT = Path(__file__).resolve().parents[1]
IMAGE = "public.ecr.aws/whitecircle/halo:hopper-1.3.0"
CONFIG = "goedel-lora-mixed.yaml"
VENV = "/opt/vllm"
PYTHON = f"{VENV}/bin/python"
VLLM_ENV = {
    "PATH": f"{VENV}/bin:/usr/local/bin:/usr/bin:/bin",
    "PYTHONPATH": "/opt/vllm_patches:/opt/nccl_compat",
    "VLLM_NCCL_SO_PATH": "/opt/halo-nccl/libnccl.so.2",
    "VLLM_USE_V2_MODEL_RUNNER": "1",
    "VLLM_ENFORCE_STRICT_TOOL_CALLING": "0",
    "VLLM_SERVER_DEV_MODE": "1",
}
PATCHES = (
    "vllm_layerwise_reload_patch.py",
    "vllm_weight_transfer_reinit_patch.py",
    "vllm_reasoning_forced_end_patch.py",
    "vllm_thinking_budget_completion_patch.py",
    "vllm_image_identity_patch.py",
    "vllm_topp_split_guard_patch.py",
    "sitecustomize.py",
)
IMAGE_FILES = (
    "uv.lock",
    "docker/nccl_pin.py",
    "docker/engine_source_patch.py",
    "docker/vllm/patches/patch_vllm_source.py",
    "docker/vllm/verify_image.py",
    *(f"docker/vllm/patches/{name}" for name in PATCHES),
    "docker/vllm/plugins/gpt_oss_text_tool_parser.py",
    "docker/vllm/plugins/gpt_oss_reasoning_parser.py",
)


def shell(command: str) -> None:
    print(f"$ {command}", flush=True)
    subprocess.run(["bash", "-ec", command], check=True)


def in_venv(command: str) -> str:
    exports = " ".join(f"{key}={value}" for key, value in VLLM_ENV.items())
    return f"env -u LD_LIBRARY_PATH {exports} {command}"


def build_vllm_and_lean(source: Path) -> None:
    """The layers modal_image.build_image adds to Halo's Hopper image."""
    shell(f"uv venv {VENV} --python $(command -v python)")
    shell(f"uv pip install --python {PYTHON} vllm==0.32.0 transformers==5.19.0")
    shell("mkdir -p /opt/halo-build /opt/halo /opt/vllm_patches")
    for name, target in (
        ("uv.lock", "/opt/halo-build/uv.lock"),
        ("docker/nccl_pin.py", "/opt/halo-build/nccl_pin.py"),
        ("docker/engine_source_patch.py", "/opt/halo/engine_source_patch.py"),
        ("docker/vllm/patches/patch_vllm_source.py", "/opt/halo/patch_vllm_source.py"),
        ("docker/vllm/verify_image.py", "/opt/halo-build/verify_image.py"),
        *((f"docker/vllm/patches/{name}", f"/opt/vllm_patches/{name}") for name in PATCHES),
        ("docker/vllm/plugins/gpt_oss_text_tool_parser.py", "/opt/gpt_oss_text_tool_parser.py"),
        ("docker/vllm/plugins/gpt_oss_reasoning_parser.py", "/opt/gpt_oss_reasoning_parser.py"),
    ):
        Path(target).write_bytes((source / name).read_bytes())
    shim = "/opt/nccl_compat/halo/weight_sync/transport"
    shell(in_venv(f"{PYTHON} /opt/halo/patch_vllm_source.py"))
    shell(
        f"uv pip install --python {PYTHON} --no-deps "
        "nvidia-nccl-cu13==$(python /opt/halo-build/nccl_pin.py /opt/halo-build/uv.lock)"
    )
    shell(
        "mkdir -p /opt/halo-nccl && ln -sf "
        f'$({PYTHON} -c "from importlib.metadata import distribution as d; '
        "print(d('nvidia-nccl-cu13').locate_file('nvidia/nccl/lib/libnccl.so.2'))\") /opt/halo-nccl/libnccl.so.2"
    )
    shell(
        f"mkdir -p {shim} && touch /opt/nccl_compat/halo/__init__.py /opt/nccl_compat/halo/weight_sync/__init__.py "
        f"{shim}/__init__.py && echo 'from vllm.distributed.device_communicators.pynccl_wrapper import *' "
        f"> {shim}/nccl_library.py"
    )
    shell(in_venv(f"{PYTHON} /opt/halo-build/nccl_pin.py /opt/halo-build/uv.lock --verify"))
    shell(in_venv(f"{PYTHON} /opt/halo-build/verify_image.py release 0.32.0"))
    shell(
        "curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0"
    )
    shell("uv pip install --system --no-deps triton==3.7.1")  # FLA refuses the image's Triton on Hopper (fla#640)


def start_vllm(model: str, gpu: str, port: int, *flags: str) -> subprocess.Popen:
    """A vLLM server on one GPU, returned once it answers /health."""
    env = VLLM_ENV | {
        "CUDA_HOME": "/usr/local/cuda",
        "PATH": f"/usr/local/cuda/bin:{VLLM_ENV['PATH']}",
        "HOME": os.environ["HOME"],
        "HF_HOME": os.environ["HF_HOME"],
        "HF_TOKEN": os.environ["HF_TOKEN"],
        "CUDA_VISIBLE_DEVICES": gpu,
    }
    server = subprocess.Popen(
        [f"{VENV}/bin/vllm", "serve", model, "--port", str(port),
         "--weight-transfer-config", json.dumps({"backend": "nccl"}), "--moe-backend", "triton",
         "--return-tokens-as-token-ids", "--tool-call-parser", "qwen3_xml", "--enable-auto-tool-choice",
         "--reasoning-parser", "qwen3",
         "--chat-template", "/workspace/jinja-templates/qwen3/qwen3.8-reasoning-effort.jinja",
         "--max-model-len", "131072", "--enable-prefix-caching", *flags],
        env=env,
    )  # fmt: skip
    deadline = time.monotonic() + 1500
    while time.monotonic() < deadline:
        if server.poll() is not None:
            raise RuntimeError(f"vLLM exited with status {server.returncode}")
        try:
            urllib.request.urlopen(f"http://localhost:{port}/health", timeout=5)
            return server
        except OSError:
            time.sleep(5)
    server.kill()
    raise RuntimeError("vLLM did not answer /health within 25 minutes")


def stop_server(server: subprocess.Popen) -> None:
    server.terminate()
    try:
        server.wait(timeout=120)
    except subprocess.TimeoutExpired:
        server.kill()


def report_threads() -> None:
    """Prints the container's thread count every 30 s: pthread_create fails here above a cap it does not report."""
    peak = 0
    while True:
        total = 0
        for status in Path("/proc").glob("[0-9]*/status"):
            try:
                total += int(status.read_text().split("Threads:")[1].split()[0])
            except (OSError, IndexError):
                continue
        if total > peak * 1.1:
            peak = total
            print(f"THREADS {total}", flush=True)
        time.sleep(5)


def train(args: argparse.Namespace, settings: dict[str, str], out: Path, log_path: Path) -> None:
    """Resumes the run from its latest checkpoint and stops it at `--stop-at`; restarts it if it fails early."""
    rl = Path("/root/competition/rl")
    env = os.environ | {
        "CUDA_VISIBLE_DEVICES": "0",
        "PATH": f"/root/.elan/bin:{os.environ['PATH']}",
        "PYTHONPATH": f"{rl}:/root/competition/harness:/workspace",
        "DIST_NCCL_TIMEOUT_MINUTES": "90",
        "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
    }
    for attempt in range(1, 4):
        if args.stop_at and time.time() > args.stop_at - 1800:
            return
        server = start_vllm(
            settings["model_name_or_path"], "1", 8000, "--revision", settings["model_revision"],
            "--served-model-name", settings["model_name"], "--gpu-memory-utilization", "0.92",
            "--logprobs-mode", "processed_logprobs",
        )  # fmt: skip
        stopped = threading.Event()
        try:
            with log_path.open("a") as log:
                trainer = subprocess.Popen(
                    ["torchrun", "--nproc_per_node=1", str(rl / "train.py"), str(rl / CONFIG), f"--output_dir={out}",
                     "--resume_from_checkpoint=true", *args.overrides.split()],
                    cwd="/workspace", env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                    start_new_session=True,
                )  # fmt: skip

                def stop(process: subprocess.Popen = trainer, flag: threading.Event = stopped) -> None:
                    print("STOP: training time is over", flush=True)
                    flag.set()
                    os.killpg(process.pid, signal.SIGKILL)
                    subprocess.run("ray stop --force", shell=True, check=False)  # its daemons hold the pipe

                timer = threading.Timer(max(args.stop_at - time.time(), 0), stop) if args.stop_at else None
                if timer:
                    timer.start()
                for line in trainer.stdout:
                    print(line, end="", flush=True)
                    log.write(line)
                    log.flush()
                    if stopped.is_set():
                        break
                status = trainer.wait()
                if timer:
                    timer.cancel()
        finally:
            subprocess.run("ray stop --force", shell=True, check=False)
            stop_server(server)
        if stopped.is_set() or status == 0:
            return
        print(f"TRAINER FAILED with status {status} (attempt {attempt} of 3)", flush=True)
        time.sleep(60)


def try_sync(api: HfApi, source: str, target: str) -> None:
    """Uploads, and only reports a failure: a network error must not end an unattended paid run."""
    for attempt in (1, 2, 3):
        try:
            api.sync_bucket(source, target, quiet=True)
            return
        except Exception as error:  # noqa: BLE001
            print(f"upload of {source} failed (attempt {attempt}): {error}", flush=True)
            time.sleep(30)


def final_eval(args: argparse.Namespace, api: HfApi, out: Path) -> None:
    """Merges the last complete checkpoint and runs the confirmation eval of modal_image.evaluate_b200 on 2 GPUs."""
    complete = [path for path in out.glob("checkpoint-*") if (path / "trainer_state.json").is_file()]
    checkpoint = max(complete, key=lambda path: int(path.name.split("-")[1]))
    step = checkpoint.name.split("-")[1]
    merged = f"/mnt/halo/merged/{args.run}-step{step}"
    print(f"FINAL EVAL of {checkpoint.name}", flush=True)
    subprocess.run(
        ["python", "scripts/after_training/merge_peft_adapters.py", "--adapter_dir", str(checkpoint),
         "--output_dir", merged, "--streaming"],
        cwd="/workspace", env=os.environ | {"PYTHONPATH": "/workspace", "OMP_NUM_THREADS": "16"}, check=True,
    )  # fmt: skip
    results = Path("/mnt/halo/eval")
    results.mkdir(parents=True, exist_ok=True)
    tasks = (Path("/root/competition/data/tasks/eval.jsonl")).read_text().splitlines()
    servers, provers = [], []
    try:
        for gpu in (0, 1):
            servers.append(
                start_vllm(
                    merged, str(gpu), 8000 + gpu, "--served-model-name", "model", "--gpu-memory-utilization", "0.93"
                )
            )
        for gpu in (0, 1):
            shard = Path(f"/tmp/eval-{gpu}.jsonl")
            shard.write_text("".join(line + "\n" for line in tasks[gpu::2]))
            provers.append(
                subprocess.Popen(
                    [
                        "python",
                        "-B",
                        "prove.py",
                        "--base-url",
                        f"http://localhost:{8000 + gpu}/v1",
                        "--model",
                        "model",
                        "--tasks",
                        str(shard),
                        "--out",
                        str(results / f"final-step{step}-{gpu}.jsonl"),
                        "--by-round",
                        "--samples",
                        str(args.samples),
                        "--concurrency",
                        "64",
                        "--max-turns",
                        "8",
                        "--max-tokens",
                        "6000",
                        "--episode-tokens",
                        "16000",
                        "--context",
                        "131072",
                        "--temperature",
                        "1.0",
                    ],
                    cwd="/root/competition/harness",
                    env=os.environ | {"PATH": f"/root/.elan/bin:{os.environ['PATH']}"},
                )  # fmt: skip
            )
        while any(prover.poll() is None for prover in provers):
            time.sleep(60)
            try_sync(api, str(results), f"hf://buckets/{args.bucket}/eval")
    finally:
        for server in servers:
            stop_server(server)
    try_sync(api, str(results), f"hf://buckets/{args.bucket}/eval")
    solved = [json.loads(line)["solved"] for path in results.glob("*.jsonl") for line in path.read_text().splitlines()]
    print(f"FINAL EVAL step {step}: {sum(solved)} of {len(solved)} attempts proved", flush=True)
    try_sync(api, merged, f"hf://buckets/{args.bucket}/merged/{args.run}-step{step}")


def job(args: argparse.Namespace) -> None:
    api = HfApi()
    source = Path("/root")
    # The container sees every host CPU (192) while its thread count is capped: Ray and gRPC size their pools by
    # the CPUs they see. Keep to the flavor's 46 vCPUs.
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:46])
    os.environ["RAY_num_server_call_thread"] = "2"  # noqa: SIM112 - Ray reads this exact spelling
    os.environ["OMP_NUM_THREADS"] = "1"
    threading.Thread(target=report_threads, daemon=True).start()
    shell("nvidia-smi; df -h /dev/shm | cat; nproc")
    build_vllm_and_lean(source)

    rl = source / "competition" / "rl"
    out = Path("/mnt/halo/runs") / args.run
    out.mkdir(parents=True, exist_ok=True)
    remote = f"hf://buckets/{args.bucket}/runs/{args.run}"
    api.sync_bucket(remote, str(out), quiet=True)
    print("restored:", sorted(path.name for path in out.iterdir()), flush=True)

    subprocess.run(["python", "-B", str(rl / "dataset.py"), "/tmp/lean-tasks", "train_mixed"], check=True)
    settings = dict(line.split(": ", 1) for line in (rl / CONFIG).read_text().splitlines() if line.startswith("model"))
    api.snapshot_download(
        settings["model_name_or_path"], revision=settings["model_revision"], ignore_patterns=["*.pth", "*.gguf"]
    )
    log_path = out.parent / f"{args.run}.log"
    log_path.touch()
    finished = threading.Event()

    def upload() -> None:
        api.sync_bucket(str(out), remote, quiet=True)
        api.batch_bucket_files(args.bucket, add=[(str(log_path), f"runs/{args.run}.{args.tag}.log")])

    def upload_periodically() -> None:
        while not finished.wait(180):
            try:
                upload()
            except Exception as error:  # noqa: BLE001 - a failed upload must not end a paid run; the next one retries
                print(f"upload failed, will retry: {error}", flush=True)

    uploader = threading.Thread(target=upload_periodically, daemon=True)
    uploader.start()
    try:
        train(args, settings, out, log_path)
    finally:
        finished.set()
        uploader.join()
        try_sync(api, str(out), remote)
        try_sync(api, str(out.parent), f"hf://buckets/{args.bucket}/runs")
    if args.samples:
        final_eval(args, api, out)


def launch(args: argparse.Namespace) -> None:
    api = HfApi()
    api.create_bucket(args.bucket, private=True, exist_ok=True)
    files = [(str(ROOT / name), f"code/{name}") for name in IMAGE_FILES]
    for path in sorted((ROOT / "competition").rglob("*")):
        relative = path.relative_to(ROOT)
        if path.is_file() and not {"notes", "__pycache__"} & set(relative.parts):
            files.append((str(path), f"code/{relative}"))
    api.batch_bucket_files(args.bucket, add=files)
    command = (
        "uv venv /opt/hfsync -q && uv pip install -q --python /opt/hfsync/bin/python 'huggingface_hub>=2.0' && "
        '/opt/hfsync/bin/python -c "from huggingface_hub import HfApi; '
        f"HfApi().sync_bucket('hf://buckets/{args.bucket}/code', '/root', quiet=True)\" && "
        f"/opt/hfsync/bin/python -u /root/competition/hf_job.py job --bucket {args.bucket} --run {args.run} "
        f"--tag {args.tag} --stop-at {args.stop_at} --samples {args.samples} --overrides='{args.overrides}'"
    )
    started = api.run_job(
        image=IMAGE,
        command=["bash", "-ec", command],
        flavor="h200x2",
        timeout=args.timeout,
        env={"HOME": "/root", "HF_HOME": "/mnt/halo/hf"},  # read when huggingface_hub is imported
        secrets={"HF_TOKEN": os.environ["HF_TOKEN"]},
        name=f"halo-lean-{args.tag}",
    )
    print(started.id, started.url)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["launch", "job"])
    parser.add_argument("--bucket", required=True, help="namespace/name of a private bucket")
    parser.add_argument("--run", default="goedel-mixed-1")
    parser.add_argument("--tag", default="test", help="names the job and its log")
    parser.add_argument("--timeout", default="45m")
    parser.add_argument("--overrides", default="", help="--key=value words for the trainer")
    parser.add_argument("--stop-at", type=float, default=0, help="Unix time at which training is stopped")
    parser.add_argument("--samples", type=int, default=0, help="final eval attempts per held-out theorem (0: none)")
    args = parser.parse_args()
    {"launch": launch, "job": job}[args.mode](args)


if __name__ == "__main__":
    sys.exit(main())
