"""Training tasks for RL: those a mining pass of the base model proved, but not at its first turn.

Eight attempts at a task the model always or never proves carry no contrast and the trainer drops them, so
tasks proved at once, not proved, not attempted or proved only past the episode output budget are left out.
`python select_tasks.py mine-train-0.jsonl mine-train-1.jsonl` rewrites data/tasks/train_rl.jsonl.
"""

# ruff: noqa: T201

import json
import sys
from pathlib import Path

TASKS = Path(__file__).parents[1] / "data" / "tasks"
# The episode output budget of rl/goedel-lora.yaml.
EPISODE_TOKENS = 16000


def main(transcripts: list[str]) -> None:
    attempts = [json.loads(line) for path in transcripts for line in Path(path).read_text().splitlines()]
    kept_ids = {a["problem"] for a in attempts if a["solved"] and a["turns"] > 1 and a["tokens"] <= EPISODE_TOKENS}
    tasks = (TASKS / "train.jsonl").read_text().splitlines()
    kept = [line for line in tasks if json.loads(line)["id"] in kept_ids]
    (TASKS / "train_rl.jsonl").write_text("".join(line + "\n" for line in kept))
    print(f"{len(attempts)} attempts, {len(kept)} of {len(tasks)} tasks kept")


if __name__ == "__main__":
    main(sys.argv[1:])
