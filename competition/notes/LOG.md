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

goedel-lean-6, step 16 (11:45): held-out 13/48 = 27.1% (before training 19/48, step 8 16/48). Share proved on
training tasks, steps 9 to 16: 0.78, 0.89, 0.66, 0.58, 0.39, 0.45, 0.55, 0.47. Turns per attempt rose from
about 4 to 5.5. No update skipped, no trajectory masked, entropy 0.30. Spend: $120.91.

goedel-lean-6 stopped at 11:52 (on the user's decision). Final comparison, both models served by vLLM with
the training chat template on all 92 held-out tasks, 3 attempts each, training budgets (8 turns, 6,000
tokens per turn, 16,000 per episode, temperature 1.0):

    modal run competition/modal_image.py::merge --checkpoint /mnt/halo/runs/goedel-lean-6/checkpoint-15 --name goedel-lean-6-step15
    modal run competition/modal_image.py::evaluate --model <model> --name <final-base|final-step15> \
        --split eval --spread 0 --samples 3 --max-turns 8 --max-tokens 6000 --episode-tokens 16000 --temperature 1.0

### Result (12:38): the trained adapter is worse than the base model

| Model | Attempts proved (92 held-out x 3) | Theorems proved at least once | Turns | Tokens per attempt |
| --- | --- | --- | --- | --- |
| Goedel-Prover-V3 | 133/276 = 48.2% | 53/92 | 5.31 | 7,475 |
| + step-15 adapter (goedel-lean-6, lr 3e-4) | 97/276 = 35.1% | 40/92 | 5.62 | 9,087 |

Per theorem: 22 worse, 0 better; difference -13.0 points, 95% bootstrap interval over theorems -18.5 to -8.0.
No server errors. Transcripts: `notes/baselines/final-{base,step15}.jsonl.gz`. The learning rate (3e-4) is the
suspected cause; not tested. Spend (Modal billing summary): $130.37.

### Full mining pass, one B200 and one H200 (13:24, bf16, Goedel)

`modal run --detach competition/modal_image.py::mine_h200` and `::mine_b200` (task split: `rl/split_mining.py`,
8 attempts per theorem, training budgets). Before mining, each runs `vllm bench serve` with random prompts,
2,000 tokens in and 400 out. Output tokens/s:

| Concurrency | H200 | B200 |
| --- | --- | --- |
| 64 | 1,287 | 2,108 |
| 128 | 1,511 | 2,552 |
| 256 | 1,452 | 2,818 |
| 512 | 1,431 | 2,617 |

Modal GPU rates: H200 $4.99/h, B200 $7.49/h; with 32 cores and 64 GiB about $7.0 and $9.5/h. Best against
best: B200 1.86x the H200, about $0.94 against $1.29 per million output tokens.

Result: both stopped by the 90-minute cap (14:54). 2,511 of 3,072 attempts (H200 1,688 of 2,000, B200 823 of
1,072), 296 theorems with all 8 attempts, no server errors. Spend for the step: about $23.7 (metered total
$154.10). Per theorem counts: `data/tasks/mining8.jsonl`; transcripts `notes/baselines/full-mine-*.jsonl.gz`.

| Of 384 training theorems | all 8 proved | mixed | none of 8 | not finished |
| --- | --- | --- | --- | --- |
| Count | 147 | 109 | 47 | 81 |

The old one-attempt filter's 124 theorems: 57 all proved, 54 mixed, 1 none, 12 unfinished; the 260 it left
out held 55 mixed ones.

Mean output tokens/s during real mining (not comparable: the B200 had the hard theorems, with about twice the
prompt tokens per second): H200 1,555 at 128 requests, B200 1,821 at 256. The KV cache was full on both
after the first quarter hour; on the B200 only about 170 of the 256 requests ran at once, the rest waited.

## Run 2: goedel-mixed-1 (two B200s, launched 16:18)

    python3 -I competition/rl/select_mixed.py     # 109 mixed theorems -> data/tasks/train_mixed.jsonl
    modal run competition/modal_image.py::check --config goedel-lora-mixed.yaml --train-set train_mixed
    modal run --detach competition/modal_image.py::train_b200

Config `rl/goedel-lora-mixed.yaml` (seed 42). Against goedel-lean-6: trains only on theorems the base model
proves in 1 to 7 of 8 attempts; learning rate 1e-4 (was 3e-4), 3 warmup steps; held-out eval before training
and every 8 steps, one attempt on each of the 92 held-out theorems.
(A first launch at 16:18 failed at startup: packed micro-batches require `per_device_eval_batch_size: 1`.) Container limit 3.25 h (about $57).
Checkpoints every 5 steps under `runs/goedel-mixed-1` on the Modal volume.

The second launch (16:25, app ap-ARoKnUcxgBVbvNwj04hMZk) runs. Weight-sync parity probe 0.000 nats.
Before training: **30 of 92 held-out theorems proved (32.6%)**, the environment's eval, one attempt each.
Step 1: about 13 minutes without the eval (rollout wait 213 s, no-grad 142 s, loss forward 143 s,
micro-steps 301 s), share proved 0.39. On two H200s the same phases of goedel-lean-6 step 1 took 323, 168,
163 and 348 s: on the trainer's side the B200 is only about 15% faster, at 1.5 times the GPU price.

Step 8 (18:06): **held-out 37 of 92 (40.2%)**, from 30 of 92 before training. Same prompts: 8 newly proved, 1
lost (exact McNemar p = 0.039, one attempt each, so to be confirmed). Turns per eval episode 4.3 -> 3.6.
Share of training attempts proved, steps 1 to 8: 0.39, 0.39, 0.30, 0.22, 0.28, 0.14, 0.41, 0.39 (different
theorems each step). No masked trajectory; entropy 0.48 to 0.61. Steps 2 to 8 took about 8 minutes each.

Run ended at 20:45 on the 3.25 h container limit, during step 25. Step 16: **held-out 42 of 92 (45.7%)**;
against the start, 12 newly proved, 0 lost (exact McNemar p < 0.001, one attempt each). Turns per eval
episode 4.35 -> 3.61 -> 3.37. Share of training attempts proved, steps 9 to 24: 0.36, 0.52, 0.30, 0.38,
0.23, 0.34, 0.47, 0.61, 0.27, 0.64, 0.48, 0.56, 0.67, 0.34, 0.63, 0.52. No masked trajectory, entropy 0.43
to 0.63. Checkpoints 10, 15, 20 on the volume (the last is step 20; steps 21 to 24 are lost). Spend: about
$60 (metered total $214.03). Log and curve: `notes/goedel-mixed-1.log.gz`, `notes/curve-goedel-mixed-1.{csv,png}`.

### Confirmation eval of goedel-mixed-1 step 20 (23:12 to 23:45, one B200)

    modal run --detach competition/modal_image.py::merge --checkpoint /mnt/halo/runs/goedel-mixed-1/checkpoint-20 \
        --name goedel-mixed-1-step20 --then-evaluate

92 held-out theorems, 4 attempts each, training budgets, temperature 1.0, vLLM, merged model, against the base
model's earlier 3 attempts (same harness, H200): **215/368 = 58.4% against 133/276 = 48.2%**; theorems proved
at least once 65 against 53; per theorem 28 better, 4 worse, 60 equal; difference +10.2 points (95% bootstrap
over theorems +5.7 to +15.2). No errors. Spend about $4.6 (metered $218.65).
Transcripts: `notes/baselines/confirm-goedel-mixed-1-step20.jsonl.gz`.

### Continuing on Hugging Face Jobs (`competition/hf_job.py`, h200x2)

Two test jobs (23:22, 23:38) failed when Halo's 128 rollout actors started: `pthread_create failed`, also
with the job limited to 46 of the 192 CPUs it sees. Third test with 64 actors.
Third test (23:48, `--rollout_actor_budget=64 --max_concurrent_rollouts=64 --eval_rollout_batch_size=64`): passed.
The job reached about 4,200 threads with 64 actors starting (cap not reported by the container). Setup about 7
minutes; resumed from checkpoint-20, weight-sync parity 0.000 nats, step 21 finished at 00:14: share proved
0.72, lr 1e-4; no-grad 177 s, loss forward 154 s, micro-steps 329 s (about 11 minutes of trainer work a step).
checkpoint-21 saved to the bucket at about 00:31. The end-of-training held-out eval (92 theorems, 64 actors)
took 1,097 s and scored 0.419 (step 16 on B200: 0.457; one attempt each, within noise). Test job closed 00:33.

Run 3 on HF (job 6b1f2da583f78225c4a38b3e, got its GPUs 00:53): resumed at step 21 at 01:02, weight-sync parity
0.000 nats. Note: `--eval_steps=32` did not apply; on resume the trainer keeps `eval_steps: 8` from
`trainer_state.json` (it warns). Evals run at 24, 32, 40, about 18 minutes each; left as is.
Step 24 held-out (in-training setup): 0.444 (step 16: 0.457, step 21: 0.419). Checkpoint-25 saved.

### Night run result (06:00)

Training stopped by the job at 05:30 at step 43; checkpoints 25, 30, 35, 40 saved (41 to 43 not). In-training
held-out: 0.444 (24), 0.468 (32), 0.460 (40). Final eval of **checkpoint-40** in the same job (merge, one vLLM
per H200, 92 theorems x 4, the confirmation settings): **221/368 = 60.1%**, 64 of 92 theorems at least once, no
errors. Against the base (133/276): +11.9 points (95% bootstrap +6.7 to +17.5), 26 better, 5 worse, 61 equal.
Against step 20 (215/368): +1.6 points (-1.9 to +5.2). Job completed 06:00; HF spend about $63 estimated from
run times at $10/h (tests included).
Files: `notes/baselines/final-goedel-mixed-1-step40.jsonl.gz`, `notes/goedel-mixed-1-hf.log.gz`,
`notes/curve-goedel-mixed-1-all.csv`, `notes/curve-goedel-mixed-1.png` (steps 1 to 20 from the Modal run,
21 to 43 from the HF job).
