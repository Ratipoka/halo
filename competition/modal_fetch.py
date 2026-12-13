"""Downloads the candidate models into the Modal volume on CPU, so no GPU waits for them.

`modal run competition/modal_fetch.py` prints the commit of each model it fetched.
"""
# ruff: noqa: T201

import modal

app = modal.App("halo-lean-fetch")
image = modal.Image.debian_slim().pip_install("huggingface_hub[hf_xet]")
volume = modal.Volume.from_name("halo-lean", create_if_missing=True, version=2)

# Pinned commits are recorded here once fetched, for reproducibility.
MODELS = ("Qwen/Qwen3.8-27B", "PrincetonPLI/Goedel-Prover-V3")


@app.function(
    image=image,
    cpu=4,
    memory=8192,
    volumes={"/mnt/halo": volume},
    secrets=[modal.Secret.from_name("huggingface-secret")],
    env={"HF_HOME": "/mnt/halo/hf", "HF_XET_HIGH_PERFORMANCE": "1"},
    timeout=3600,
)
def fetch(model: str) -> str:
    from huggingface_hub import snapshot_download

    path = snapshot_download(model, ignore_patterns=["*.pth", "*.gguf"])
    volume.commit()
    return f"{model} {path.rsplit('/', 1)[-1]}"


@app.local_entrypoint()
def main() -> None:
    for line in fetch.map(MODELS):
        print(line)
