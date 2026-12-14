# Submission

<!-- One page at most. This file says in words what submission.yaml says in fields, so keep the two in step:
update this file in the same commit as the manifest, and state no number here that the manifest does not hold. -->

## Track

- Track: ft-hf
- Model: PrincetonPLI/Goedel-Prover-V3
- Best-use tracks: modal
- Team lead: @Ratipoka
- Branch of the public fork that holds the final code: work

## What changed and why

Multi-turn RL for proving that Lean 4 programs are correct, with core Lean only. A Halo environment
(`competition/rl/lean_environment.py`) lets the model submit a file, read the compiler's errors and retry. Halo's
online GRPO trains a LoRA adapter on the theorems the base model proves in some attempts but not all, the ones
whose attempts carry a learning signal. No change to Halo itself.

## Result

Share of attempts accepted by Lean on 92 held-out theorems, 3 attempts each: **48.2% base, 59.4% trained**
(H200, up to 8 turns, temperature 1.0, training seed 42; the evaluation was not seeded).

- Trained model with 4 attempts each: 60.1% (221/368).
- Theorems proved at least once in 3 attempts: 53 base, 63 trained.
- Step 20 checkpoint, 4 attempts each: 58.4%.
- In-training eval (other sampling settings, 1 attempt): 32.6% before, 46.0% at step 40.
- An earlier run at learning rate 3e-4 got worse: 35.1% against 48.2%.

## How to reproduce

With a vLLM server serving the model as `model` and Lean 4.36.0 on PATH:

```bash
python competition/harness/prove.py --base-url http://localhost:8000/v1 --model model \
  --tasks competition/data/tasks/eval.jsonl --out /tmp/eval-run.jsonl --by-round --samples 3 --concurrency 48 \
  --max-turns 8 --max-tokens 6000 --episode-tokens 16000 --context 131072 --temperature 1.0
```

One H200, about 30 minutes. Training: `competition/rl/goedel-lora-mixed.yaml`, launched by
`competition/modal_image.py::train_b200` and continued by `competition/hf_job.py`.

## What it builds on

PrincetonPLI/Goedel-Prover-V3 (commit a3c768ef80fa584bee63777bc68eecaf6c0858ca), a fine-tune of Qwen/Qwen3.8-27B.
The programs of the dataset were written for this work: ideas by Claude Opus 5.5, programs and reference proofs
by Claude Haiku 5.5.

## Limits

Held-out scores guided the learning-rate choice. Training and held-out theorems come from one collection of
programs, split by file. The gain of step 40 over step 20 is within noise. No Mathlib.

## Acknowledgment

<!-- Filled once per participant, after reading the Competition Terms and the README of this branch. -->

- Rules read and accepted by: @Ratipoka, 2026-12-12
