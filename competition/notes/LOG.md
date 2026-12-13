# Experiment log: multi-turn RL for Lean proofs with Halo

Times are CET, December 2026. Numbers are measured unless marked as an estimate.

## Task

- 127 Lean 4 programs with theorems (core Lean only, no Mathlib), written before the runs, in `data/examples`.
- Each theorem is one task: prove it; theorems stated before it may be used, later ones may not
  (`harness/tasks.py`). 476 tasks: **384 train (103 files), 92 held out (24 files)**, split by file hash.
- Checker (`harness/verify.py`, `Check.lean`): compares elaborated statement types, allows only `propext`,
  `Classical.choice`, `Quot.sound`, refuses metaprogramming. Accepts 476/476 reference proofs and 0/476
  unsolved statements. Lean 4.36.0.

## Baselines on an RTX 3090 (Goedel-Prover-V3, Q4_K_M GGUF, llama.cpp 767a4df), whole-file tasks

- Easiest 20 files: 18 solved; the 2 others ended on a server error (runaway tool call).
- `sieve-of-eratosthenes` (needs 8 helper lemmas): failed after 40 turns.
- llama.cpp packaged builds (conda 9923, 10751) could not load this GGUF (`ssm_beta` tensor); a source
  build could. Transcripts: `notes/*.jsonl`.

## Running on Modal

- One image holds Halo 1.3.0's trainer (`hopper-1.3.0`) and vLLM 0.32.0 in a virtualenv with Halo's
  patches (`modal_image.py`). Halo's `verify_image.py` passes on it.
- Smoke test on 2x H100: 3 online GRPO steps, 3 NCCL weight pushes accepted.
- vLLM startup on H200 failed once: flashinfer compiled kernels with the virtualenv's `nvcc`, which does
  not match the CUDA headers. Fixed with `CUDA_HOME=/usr/local/cuda` for the server.
- Model commits: `Qwen/Qwen3.8-27B` 37561816e66b5b9153b1b64c10968c18c1e6f4a0,
  `PrincetonPLI/Goedel-Prover-V3` a3c768ef80fa584bee63777bc68eecaf6c0858ca.

## Model choice (held-out tasks, one H200 each, bf16, up to 12 turns)

48 tasks spread over the eval split by reference-proof length, 2 attempts each, temperature 0.7, vLLM 0.32.0.
Transcripts: `notes/baselines/{goedel2,qwen2}.jsonl`.

- Goedel-Prover-V3: 57 of 93 finished attempts proved (3 still running when stopped), 25 at the first turn.
- Qwen3.8-27B: stopped after 22 attempts on the easiest tasks, 20 proved.
- On the 15 tasks both finished: Goedel 28/30 with 3,440 tokens per attempt, Qwen 20/22 with 12,811.

Choice: Goedel-Prover-V3 (similar solve rate, 3.7x fewer tokens, and room left to improve).

The training set is filtered by a mining pass: one attempt per training task (8 turns); tasks proved at
the first turn are dropped (`rl/select_tasks.py`).

Mining result: 342 of 384 training tasks attempted before the cutoff, 222 proved within 8 turns, 92 proved
at the first turn and dropped; **292 training tasks** (`data/tasks/train_rl.jsonl`, unattempted ones kept).

## Training runs

Environment: `rl/lean_environment.py` (Halo `AsyncNativeToolUseEnvironment`, one tool `check_proof`, reward 1
if the file verifies, else 0). Launch: `modal run --detach competition/modal_image.py::train --run <name>`
(trainer on GPU 0, vLLM on GPU 1 of one 2x H200 container). Config: `rl/goedel-lora.yaml`.

| Run | Started (CET) | Outcome |
| --- | --- | --- |
| run1 | 03:13 | failed: the job's log file sat in the output directory, which Halo requires empty |
| goedel-lean-1 | 03:18 | failed: a local dataset must be a `save_to_disk` directory (`rl/dataset.py`) |
| goedel-lean-2 | 03:24 | failed: FLA refuses the image's Triton 3.6.0 on Hopper (wrong gated-linear-attention gradients, fla#640); the Modal image now installs Triton 3.7.1 for the trainer |
| goedel-lean-3 | 03:32 | stopped at 04:16: 12k tokens/turn, no episode cap; the starting eval (92 tasks) took over 30 minutes (one straggler episode alone for ~20 min, then log-prob passes over very long rows); 61% of episodes truncated |
| goedel-lean-4 | 04:17 | 6k tokens/turn, 16k per episode, 48 eval tasks; **base model: 19/48 = 39.6%**; step 1 1069 s, step 2 443 s; 6 of 8 task groups per step carried no contrast; stopped after step 2 |
| goedel-lean-5 | 05:03 | 124 moderate tasks, learning rate 2.5e-5 (2-step warmup), no starting eval (same model and tasks as goedel-lean-4's) |

Weight-sync parity probe at startup (goedel-lean-3): the engine's log-probs sit 0.000 nats from the trainer's.

Task filter for goedel-lean-5: proved by the mining pass, at turn 2 to 8, within 16,000 tokens
(`rl/select_tasks.py`), 124 of 384. Reason: eight attempts at a task that is always or never proved give
no contrast, and Halo's `drop_degenerate_groups` removes them.

Base model on the 48 eval tasks (training budget: 8 turns, 16k tokens): reward 0.396; 40% of episodes
ran out of the output budget, 60% truncated overall; 4.6 turns and 7,479 generated tokens per episode.

goedel-lean-5, first 5 steps: share proved on training tasks 0.69, 0.69, 0.42, 0.67, 0.75; task groups with
no contrast 62%, then 25 to 38% (75% before the filter). No update skipped, no sample masked by the
importance-sampling bands. About 10.5 minutes per step; py-spy shows the trainer GPU busy the whole time
(no-grad scoring pass plus the update over about 450k tokens), with generation overlapped by prefetch.

Step-8 eval (learning rate 2.5e-5): 17/48 = 35.4% (base 19/48): no measurable change. To get a visible
effect in the steps left, the run was stopped after the step-10 checkpoint and resumed with three times the
learning rate. Halo restores the old rate from `scheduler.pt`; deleting that file restarts only the LR
schedule (2-step warmup), keeping adapters, optimizer state and data position:

    modal volume rm halo-lean runs/goedel-lean-5/checkpoint-10/scheduler.pt
    modal run --detach competition/modal_image.py::train --run goedel-lean-5 --overrides "--learning_rate=7.5e-5"

Held-out after 16 steps: 15/48 (19/48 before training, 17/48 at step 8). Measured on checkpoint-15, the
adapter changed the weights by 1.3e-5 RMS (mean |B| 1.2e-4), about 0.1% of their size: the three scores
differ by sampling noise, not by training. goedel-lean-5 stopped at step 16 (08:25).

goedel-lean-6 (from the base model): the same config with learning rate 3e-4.

goedel-lean-6, launched 08:19 (learning rate 3e-4, 2-step warmup). Steps 1 to 8, share proved on training
tasks: 0.66, 0.59, 0.45, 0.59, 0.81, 0.78, 0.66, 0.48. Step-8 held-out: 16/48 = 33.3%. No update skipped;
masked trajectories at most 2.5%; entropy 0.28 to 0.51. Phase times of step 1: rollout wait 323 s, no-grad
scoring 168 s, loss forward 163 s, micro-steps 348 s.

Spend (Modal billing summary, 08:55): $85.11.
