"""One Modal image holding Halo's trainer and, in /opt/vllm, Halo's vLLM 0.32.0 rollout server.

`modal run competition/modal_image.py` builds it, checks what it can on a CPU, then runs three online GRPO steps on two GPUs, one for the trainer and one for the server.
The vLLM steps repeat Dockerfile.vllm (release tag) inside a virtualenv; its verify scripts gate the build.
"""
# ruff: noqa: T201

import json
import os
import re
import subprocess
import time
import urllib.request
from pathlib import Path

import modal

REPO = Path(__file__).resolve().parent.parent
VENV = "/opt/vllm"
PYTHON = f"{VENV}/bin/python"
# Dockerfile.vllm's ENV. LD_LIBRARY_PATH and the trainer's PYTHONPATH must not reach the server.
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


def in_venv(command: str) -> str:
    exports = " ".join(f"{key}={value}" for key, value in VLLM_ENV.items())
    return f"env -u LD_LIBRARY_PATH {exports} {command}"


def build_image(arch: str = "hopper") -> modal.Image:
    """The image of both stacks on Halo's `arch` base; `competition/` is mounted at /root/competition at start."""
    image = (
        modal.Image.from_registry(f"public.ecr.aws/whitecircle/halo:{arch}-1.3.0")
        .entrypoint([])
        .run_commands(
            f"uv venv {VENV} --python $(command -v python)",
            f"uv pip install --python {PYTHON} vllm==0.32.0 transformers==5.19.0",
        )
        .add_local_file(REPO / "uv.lock", "/opt/halo-build/uv.lock", copy=True)
        .add_local_file(REPO / "docker/nccl_pin.py", "/opt/halo-build/nccl_pin.py", copy=True)
        .add_local_file(REPO / "docker/engine_source_patch.py", "/opt/halo/engine_source_patch.py", copy=True)
        .add_local_file(REPO / "docker/vllm/patches/patch_vllm_source.py", "/opt/halo/patch_vllm_source.py", copy=True)
        .add_local_file(REPO / "docker/vllm/verify_image.py", "/opt/halo-build/verify_image.py", copy=True)
    )
    for name in PATCHES:
        image = image.add_local_file(REPO / "docker/vllm/patches" / name, f"/opt/vllm_patches/{name}", copy=True)
    for name in ("gpt_oss_text_tool_parser.py", "gpt_oss_reasoning_parser.py"):
        image = image.add_local_file(REPO / "docker/vllm/plugins" / name, f"/opt/{name}", copy=True)
    shim = "/opt/nccl_compat/halo/weight_sync/transport"
    image = image.run_commands(
        in_venv(f"{PYTHON} /opt/halo/patch_vllm_source.py"),
        f"uv pip install --python {PYTHON} --no-deps "
        "nvidia-nccl-cu13==$(python /opt/halo-build/nccl_pin.py /opt/halo-build/uv.lock)",
        "mkdir -p /opt/halo-nccl && ln -s "
        f'$({PYTHON} -c "from importlib.metadata import distribution as d; '
        "print(d('nvidia-nccl-cu13').locate_file('nvidia/nccl/lib/libnccl.so.2'))\") /opt/halo-nccl/libnccl.so.2",
        f"mkdir -p {shim} && touch /opt/nccl_compat/halo/__init__.py /opt/nccl_compat/halo/weight_sync/__init__.py "
        f"{shim}/__init__.py && echo 'from vllm.distributed.device_communicators.pynccl_wrapper import *' "
        f"> {shim}/nccl_library.py",
        in_venv(f"{PYTHON} /opt/halo-build/nccl_pin.py /opt/halo-build/uv.lock --verify"),
        in_venv(f"{PYTHON} /opt/halo-build/verify_image.py release 0.32.0"),
        # Lean checks the proofs in the RL environment.
        "curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y "
        "--default-toolchain leanprover/lean4:v4.36.0",
    )
    # The trainer's Triton only: the image's version computes wrong gradients for the gated linear attention of
    # Qwen3.5-family models on Hopper (fla-org/flash-linear-attention#640), and FLA refuses to run on it.
    return image.run_commands("uv pip install --system --no-deps triton==3.7.1") if arch == "hopper" else image


app = modal.App("halo-lean")


def with_competition(arch: str) -> modal.Image:
    if not modal.is_local():
        return modal.Image.debian_slim()
    ignore = ["**/__pycache__/**", "notes/**"]
    return build_image(arch).add_local_dir(REPO / "competition", "/root/competition", ignore=ignore)


image = with_competition("hopper")
blackwell_image = with_competition("blackwell")
volume = modal.Volume.from_name("halo-lean", create_if_missing=True, version=2)
secrets = [modal.Secret.from_name("huggingface-secret")]


def start_vllm(model: str, *flags: str, gpu: str = "1", port: int = 8000) -> subprocess.Popen:
    """Starts the rollout server and returns once it answers /health; raises if it exits first."""
    # vLLM compiles sampling kernels at startup; the virtualenv's own nvcc does not match the CUDA headers.
    env = VLLM_ENV | {
        "CUDA_HOME": "/usr/local/cuda",
        "PATH": f"/usr/local/cuda/bin:{VLLM_ENV['PATH']}",
        "HOME": os.environ.get("HOME", "/root"),
        "HF_HOME": "/mnt/halo/hf",
        "HF_TOKEN": os.environ.get("HF_TOKEN", ""),
        "CUDA_VISIBLE_DEVICES": gpu,
    }
    server = subprocess.Popen(
        [
            f"{VENV}/bin/vllm",
            "serve",
            model,
            "--port",
            str(port),
            "--weight-transfer-config",
            json.dumps({"backend": "nccl"}),
            "--moe-backend",
            "triton",
            "--return-tokens-as-token-ids",
            *flags,
        ],
        env=env,
    )
    deadline = time.monotonic() + 900
    while time.monotonic() < deadline:
        if server.poll() is not None:
            raise RuntimeError(f"vLLM exited with status {server.returncode}")
        try:
            urllib.request.urlopen(f"http://localhost:{port}/health", timeout=5)
            return server
        except OSError:
            time.sleep(5)
    server.kill()
    raise RuntimeError("vLLM did not answer /health within 15 minutes")


RECIPE = "examples/grpo/online/qwen3/online-grpo-qwen3-4b-smoke.yaml"
SMOKE_MODEL = "Qwen/Qwen3-0.6B"
TRAINER_ENV = {"PYTHONPATH": "/workspace", "HF_HOME": "/mnt/halo/hf"}


@app.function(image=image, cpu=4, memory=16384, volumes={"/mnt/halo": volume}, secrets=secrets, timeout=1800)
def prepare(model: str = SMOKE_MODEL) -> None:
    """Everything the GPU run can fail on without a GPU: downloads, paths and imports."""
    env = os.environ | TRAINER_ENV
    for script in (
        f"from huggingface_hub import snapshot_download as get; get({model!r}, ignore_patterns=['*.pth', '*.gguf'])",
        "from datasets import load_dataset; load_dataset('openai/gsm8k', 'main', revision='main')",
        "import halo.trainers, trl",
    ):
        subprocess.run(["python", "-c", script], cwd="/workspace", env=env, check=True)
    for path in (RECIPE, "scripts/training/grpo/online.py"):
        if not Path("/workspace", path).is_file():
            raise FileNotFoundError(f"the image holds no {path}")
    # `vllm serve --help` needs a GPU to infer the device.
    subprocess.run(in_venv(f"{PYTHON} -c 'import vllm'"), shell=True, check=True)
    volume.commit()


@app.function(image=image, gpu="H100:2", volumes={"/mnt/halo": volume}, secrets=secrets, timeout=1200)
def smoke(model: str = SMOKE_MODEL) -> None:
    """Three online GRPO steps: the trainer on GPU 0 pushes its weights to vLLM on GPU 1 over NCCL."""
    server = start_vllm(model, "--logprobs-mode", "processed_logprobs", "--enable-prefix-caching", gpu="1")
    try:
        subprocess.run(
            [
                "torchrun",
                "--nproc_per_node=1",
                "scripts/training/grpo/online.py",
                RECIPE,
                f"--model_name_or_path={model}",
                "--output_dir=/tmp/smoke",
            ],
            cwd="/workspace",
            env=os.environ | TRAINER_ENV | {"CUDA_VISIBLE_DEVICES": "0"},
            check=True,
        )
        if server.poll() is not None:
            raise RuntimeError(f"vLLM exited with status {server.returncode} during training")
        subprocess.run(["nvidia-smi"], check=True)
    finally:
        server.terminate()
        volume.commit()


LEAN_PATH = f"/root/.elan/bin:{os.environ.get('PATH', '')}"


@app.function(image=image, gpu="H200", cpu=24, memory=65536, volumes={"/mnt/halo": volume}, secrets=secrets,
              timeout=2700, max_containers=2)  # fmt: skip
def evaluate(
    model: str, name: str, spread: int = 48, samples: int = 1, max_turns: int = 12, split: str = "eval",
    shard: int = 0, shards: int = 1, max_tokens: int = 16000, episode_tokens: int = 0, temperature: float = 0.7,
) -> None:  # fmt: skip
    prove_split(model, name, spread, samples, max_turns, split, shard, shards, max_tokens, episode_tokens, temperature)


def prove_split(
    model: str, name: str, spread: int, samples: int, max_turns: int, split: str, shard: int, shards: int,
    max_tokens: int, episode_tokens: int, temperature: float, concurrency: int = 48,
) -> None:  # fmt: skip
    """Solve rate of `model` on one shard of a task split, served by vLLM on one GPU. `spread=0` runs every task."""
    lines = (Path("/root/competition/data/tasks") / f"{split}.jsonl").read_text().splitlines()
    tasks = Path("/tmp/tasks.jsonl")
    tasks.write_text("".join(line + "\n" for line in lines[shard::shards]))
    server = start_vllm(
        model,
        "--tool-call-parser", "qwen3_xml", "--enable-auto-tool-choice", "--reasoning-parser", "qwen3",
        "--max-model-len", "131072", "--gpu-memory-utilization", "0.93", "--enable-prefix-caching",
        "--served-model-name", "model",
        "--chat-template", "/workspace/jinja-templates/qwen3/qwen3.8-reasoning-effort.jinja",
        gpu="0",
    )  # fmt: skip
    out = Path("/mnt/halo/eval")
    out.mkdir(parents=True, exist_ok=True)
    try:
        prover = subprocess.Popen(
            [
                "python", "-B", "prove.py", "--base-url", "http://localhost:8000/v1", "--model", "model",
                "--tasks", str(tasks), "--out", str(out / f"{name}.jsonl"), "--by-round",
                "--spread", str(spread), "--samples", str(samples), "--concurrency", str(concurrency),
                "--max-turns", str(max_turns), "--max-tokens", str(max_tokens), "--context", "131072",
                "--episode-tokens", str(episode_tokens), "--temperature", str(temperature),
            ],
            cwd="/root/competition/harness",
            env=os.environ | {"PATH": LEAN_PATH},
        )  # fmt: skip
        while prover.poll() is None:
            time.sleep(30)
            volume.commit()
        if prover.returncode:
            raise RuntimeError(f"prove.py exited with status {prover.returncode}")
    finally:
        server.terminate()
        volume.commit()


def write_dataset(folder: str, train_set: str = "train_rl") -> None:
    subprocess.run(["python", "-B", "/root/competition/rl/dataset.py", folder, train_set], check=True)


def run_training(config: str, overrides: str, run: str, train_set: str) -> None:
    """Multi-turn GRPO: the trainer on GPU 0, vLLM on GPU 1. `overrides` are `--key=value` words."""
    rl = Path("/root/competition/rl")
    settings = dict(line.split(": ", 1) for line in (rl / config).read_text().splitlines() if line.startswith("model"))
    write_dataset("/tmp/lean-tasks", train_set)
    out = Path("/mnt/halo/runs") / run
    out.mkdir(parents=True, exist_ok=True)
    server = start_vllm(
        settings["model_name_or_path"],
        "--revision", settings["model_revision"], "--served-model-name", settings["model_name"],
        "--tool-call-parser", "qwen3_xml", "--enable-auto-tool-choice", "--reasoning-parser", "qwen3",
        "--chat-template", "/workspace/jinja-templates/qwen3/qwen3.8-reasoning-effort.jinja",
        "--max-model-len", "131072", "--gpu-memory-utilization", "0.92", "--enable-prefix-caching",
        "--logprobs-mode", "processed_logprobs",
        gpu="1",
    )  # fmt: skip
    env = (
        os.environ
        | TRAINER_ENV
        | {
            "CUDA_VISIBLE_DEVICES": "0",
            "PATH": LEAN_PATH,
            "PYTHONPATH": "/root/competition/rl:/root/competition/harness:/workspace",
            "DIST_NCCL_TIMEOUT_MINUTES": "90",
            "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
        }
    )
    try:
        with (out.parent / f"{run}.log").open("a") as log:
            trainer = subprocess.Popen(
                [
                    "torchrun", "--nproc_per_node=1", str(rl / "train.py"), str(rl / config),
                    f"--output_dir={out}", *overrides.split(),
                ],
                cwd="/workspace", env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )  # fmt: skip
            for count, line in enumerate(trainer.stdout):
                print(line, end="", flush=True)
                log.write(line)
                if count % 200 == 0:
                    log.flush()
                    volume.commit()
        if trainer.wait():
            raise RuntimeError(f"the trainer exited with status {trainer.returncode}")
    finally:
        server.terminate()
        volume.commit()


@app.function(image=image, cpu=8, memory=32768, volumes={"/mnt/halo": volume}, secrets=secrets, timeout=900)
def check(config: str = "goedel-lora.yaml", train_set: str = "train_rl") -> None:
    """The training run's config, template and environment, tried on CPU."""
    write_dataset("/tmp/lean-tasks", train_set)
    env = os.environ | TRAINER_ENV | {"PATH": LEAN_PATH}
    env["PYTHONPATH"] = "/root/competition/rl:/root/competition/harness:/workspace"
    rl = "/root/competition/rl"
    subprocess.run(["python", "-B", f"{rl}/check.py", f"{rl}/{config}"], cwd="/workspace", env=env, check=True)


@app.function(image=image, cpu=16, memory=131072, volumes={"/mnt/halo": volume}, secrets=secrets, timeout=3600)
def merge(checkpoint: str, name: str, then_evaluate: bool = False) -> None:
    """Folds a training checkpoint's LoRA adapter into its base model, at /mnt/halo/merged/{name} (CPU)."""
    out = f"/mnt/halo/merged/{name}"
    subprocess.run(
        ["python", "scripts/after_training/merge_peft_adapters.py", "--adapter_dir", checkpoint,
         "--output_dir", out, "--streaming"],
        cwd="/workspace", env=os.environ | TRAINER_ENV, check=True,
    )  # fmt: skip
    volume.commit()
    if then_evaluate:
        evaluate_b200.spawn(out, f"confirm-{name}")


# 75 minutes of one B200 is about $11; a run on schedule takes about half.
@app.function(image=blackwell_image, gpu="B200", cpu=16, memory=65536, volumes={"/mnt/halo": volume},
              secrets=secrets, timeout=4500, max_containers=1)  # fmt: skip
def evaluate_b200(model: str, name: str, samples: int = 4) -> None:
    """The 92 held-out theorems under the training budgets, `samples` attempts each."""
    prove_split(model, name, 0, samples, 8, "eval", 0, 1, 6000, 16000, 1.0, concurrency=128)


@app.function(image=image, gpu="H200:2", cpu=32, memory=131072, volumes={"/mnt/halo": volume}, secrets=secrets,
              timeout=8 * 3600, max_containers=1)  # fmt: skip
def train(
    config: str = "goedel-lora.yaml", overrides: str = "", run: str = "run1", train_set: str = "train_rl"
) -> None:
    run_training(config, overrides, run, train_set)


# The timeout is the budget: 3.25 hours of two B200s is about $57.
@app.function(image=blackwell_image, gpu="B200:2", cpu=32, memory=131072, volumes={"/mnt/halo": volume},
              secrets=secrets, timeout=11700, max_containers=1)  # fmt: skip
def train_b200(
    config: str = "goedel-lora-mixed.yaml", overrides: str = "", run: str = "goedel-mixed-1",
    train_set: str = "train_mixed",
) -> None:  # fmt: skip
    run_training(config, overrides, run, train_set)


MINED_MODEL = "PrincetonPLI/Goedel-Prover-V3"


def bench(gpu: str, levels: tuple[int, ...] = (64, 128, 256, 512)) -> int:
    """Output tokens/s of the running server on 2,000-in, 400-out random prompts at each concurrency. Returns the
    smallest level within 5% of the fastest, or 128 if no level reported."""
    env = VLLM_ENV | {"HOME": os.environ.get("HOME", "/root"), "HF_HOME": "/mnt/halo/hf"}
    speeds = {}
    for level in levels:
        run = subprocess.run(
            [f"{VENV}/bin/vllm", "bench", "serve", "--backend", "openai", "--endpoint", "/v1/completions",
             "--base-url", "http://localhost:8000", "--model", "model", "--tokenizer", MINED_MODEL,
             "--dataset-name", "random", "--random-input-len", "2000", "--random-output-len", "400",
             "--ignore-eos", "--num-prompts", str(max(2 * level, 128)), "--max-concurrency", str(level),
             "--seed", str(level)],
            env=env, capture_output=True, text=True,
        )  # fmt: skip
        found = re.search(r"Output token throughput \(tok/s\):\s+([0-9.]+)", run.stdout)
        if found is None:
            print(f"BENCH {gpu} concurrency={level} failed: {(run.stdout + run.stderr)[-1500:]}", flush=True)
            continue
        speeds[level] = float(found[1])
        print(f"BENCH {gpu} concurrency={level} output_tok_s={speeds[level]:.0f}", flush=True)
    return min((c for c, s in speeds.items() if s >= 0.95 * max(speeds.values())), default=128)


def mine(gpu: str, samples: int) -> None:
    """Speed sweep, then `samples` attempts at each task of data/tasks/mine_{gpu}.jsonl under the training budgets."""
    server = start_vllm(
        MINED_MODEL,
        "--tool-call-parser", "qwen3_xml", "--enable-auto-tool-choice", "--reasoning-parser", "qwen3",
        "--max-model-len", "131072", "--gpu-memory-utilization", "0.93", "--enable-prefix-caching",
        "--max-num-seqs", "512", "--served-model-name", "model",
        "--chat-template", "/workspace/jinja-templates/qwen3/qwen3.8-reasoning-effort.jinja",
        gpu="0",
    )  # fmt: skip
    out = Path("/mnt/halo/mine")
    out.mkdir(parents=True, exist_ok=True)
    try:
        concurrency = bench(gpu)
        print(f"MINE {gpu} concurrency={concurrency}", flush=True)
        prover = subprocess.Popen(
            [
                "python", "-B", "prove.py", "--base-url", "http://localhost:8000/v1", "--model", "model",
                "--tasks", f"/root/competition/data/tasks/mine_{gpu}.jsonl",
                "--out", str(out / f"{gpu}-{int(time.time())}.jsonl"), "--samples", str(samples),
                "--concurrency", str(concurrency), "--max-turns", "8", "--max-tokens", "6000",
                "--episode-tokens", "16000", "--context", "131072", "--temperature", "1.0",
            ],
            cwd="/root/competition/harness",
            env=os.environ | {"PATH": LEAN_PATH},
        )  # fmt: skip
        while prover.poll() is None:
            time.sleep(60)
            volume.commit()
        if prover.returncode:
            raise RuntimeError(f"prove.py exited with status {prover.returncode}")
    finally:
        server.terminate()
        volume.commit()


# 90 minutes of one of each costs under $25.
@app.function(image=image, gpu="H200", cpu=32, memory=65536, volumes={"/mnt/halo": volume}, secrets=secrets,
              timeout=5400, max_containers=1)  # fmt: skip
def mine_h200(samples: int = 8) -> None:
    mine("h200", samples)


@app.function(image=blackwell_image, gpu="B200", cpu=32, memory=65536, volumes={"/mnt/halo": volume},
              secrets=secrets, timeout=5400, max_containers=1)  # fmt: skip
def mine_b200(samples: int = 8) -> None:
    mine("b200", samples)


@app.local_entrypoint()
def main() -> None:
    prepare.remote()
    smoke.remote()
