# Summary of the work (Dec 12 to 14)

Details and exact commands: `notes/LOG.md`.

## Goal

Teach a model to prove that Lean 4 programs are correct (core Lean, no Mathlib), with multi-turn RL in Halo:
the model submits a file, reads Lean's errors, and tries again, up to 8 turns. Reward: 1 if the proof checks.

- Model: `PrincetonPLI/Goedel-Prover-V3` (a Qwen3.8-27B fine-tune). Track `ft-hf`.
- Data: 384 training theorems and 92 held-out theorems, split by program file (no overlap).
- Method: online GRPO, LoRA rank 32, 8 attempts per theorem, 8 theorems a step, all in bf16.

## Result

| 92 held-out theorems | Base model | Step 20 | **Step 40 (final)** |
| --- | --- | --- | --- |
| Attempts proved | 48.2% (133/276) | 58.4% (215/368) | **60.1% (221/368)** |
| Theorems proved at least once | 53 | 65 | 64 |

- **Base to step 40:** +11.9 points (95% interval +6.7 to +17.5); 26 theorems better, 5 worse, 61 equal.
- **Step 20 to step 40:** +1.6 points (95% interval -1.9 to +5.2), which is not a measurable difference. Most
  of the gain was there by step 20.
- Sampling: temperature 1.0, top_p 0.95, top_k 20 (the model's defaults); up to 8 turns, 16,000 tokens.

Scores during training (another setup, sampling filters off): 32.6% → 40.2% (step 8) → 45.7% (16) → 44.4% (24)
→ 46.8% (32) → 46.0% (40). Compare numbers only within one setup. Curve: `notes/curve-goedel-mixed-1.png`.

## What we learned

1. **Which theorems to train on matters.** Only theorems the model sometimes proves give a learning signal.
   Proving each of the 384 eight times found 147 always proved, 109 sometimes, 47 never (81 unfinished).
2. **Learning rate and task choice.** 2.5e-5 barely moved the weights, 3e-4 made the model
   worse (48.2% → 35.1%), and 1e-4 on the 109 "sometimes" theorems improved it. The last two changes came
   together, so their effects are not separated.
3. **B200 vs H200.** Inference: B200 1.86x faster on a synthetic test, about 27% cheaper per token. Training:
   the B200's trainer was only about 15% faster than the H200's, at 1.5x the price.
4. **Hugging Face Jobs needs one fix:** 64 rollout workers instead of 128, or the job hits a thread limit.

## Where things are

| What | Where |
| --- | --- |
| Final checkpoint (step 40), full | private HF bucket `hencreve/halo-lean-run`, `runs/goedel-mixed-1/checkpoint-40` |
| Final merged model (55 GB) | same bucket, `merged/goedel-mixed-1-step40` |
| LoRA adapter backups | laptop, `../checkpoint-backups/` (outside the repository) |
| Step 20 checkpoint and merged model | Modal volume `halo-lean` |
| Config | `rl/goedel-lora-mixed.yaml` |
| Environment and proof checker | `rl/lean_environment.py`, `harness/` |
| Modal and Hugging Face launchers | `modal_image.py`, `hf_job.py` |
| Transcripts and logs | `notes/` |

## Keep in mind

- **Held-out scores guided choices** (the learning rate), so the held-out set is not fully untouched.
- The final checkpoint is the last one saved, not the best-scoring one.
- The base model was tested with 3 attempts per theorem on H200, the trained ones with 4.
- **The HF token is in the agent's session log:** remove it before attaching logs, and revoke it.

## Night run (Dec 14)

Hugging Face, two H200s: resumed at step 21, stopped at 05:30 at step 43 (steps 41 to 43 are not saved). The
step 40 checkpoint was merged and tested; the job ended at 06:00. Nothing is running now.
