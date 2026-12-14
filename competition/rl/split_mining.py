"""Splits the training tasks between two GPUs for a full mining pass, the harder ones to the faster GPU.

`python split_mining.py mine-train-0.jsonl mine-train-1.jsonl` reads the one-attempt pass's transcripts and writes
data/tasks/mine_{h200,b200}.jsonl. Both files start at the medium tasks, so a run cut short misses the extremes.
"""
# ruff: noqa: T201

import json
import sys
from pathlib import Path

TASKS = Path(__file__).parents[1] / "data" / "tasks"
# Share of the estimated output tokens the B200 takes: an expected speed of 1.4 H200s.
B200_SHARE = 0.58


def main(transcripts: list[str]) -> None:
    prior = {}
    for path in transcripts:
        for line in Path(path).read_text().splitlines():
            attempt = json.loads(line)
            prior[attempt["problem"]] = attempt
    mean_tokens = sum(a["tokens"] for a in prior.values()) / len(prior)

    def difficulty(task: dict) -> tuple:
        attempt = prior.get(task["id"])
        turns = 5 if attempt is None else attempt["turns"] if attempt["solved"] else 20
        return turns, task["reference_lines"], task["id"]

    def cost(task: dict) -> float:
        return min(prior[task["id"]]["tokens"], 16000) if task["id"] in prior else mean_tokens

    tasks = sorted(map(json.loads, (TASKS / "train.jsonl").read_text().splitlines()), key=difficulty)
    total, taken, cut = sum(map(cost, tasks)), 0.0, len(tasks)
    while taken < B200_SHARE * total:
        cut -= 1
        taken += cost(tasks[cut])
    for name, part in (("h200", tasks[:cut][::-1]), ("b200", tasks[cut:])):
        (TASKS / f"mine_{name}.jsonl").write_text("".join(json.dumps(task) + "\n" for task in part))
        print(f"{name}: {len(part)} tasks, {sum(map(cost, part)) / total:.0%} of the estimated tokens")


if __name__ == "__main__":
    main(sys.argv[1:])
