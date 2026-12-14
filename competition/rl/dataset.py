"""The RL run's dataset: the selected training tasks and the held-out ones, as a `save_to_disk` directory.

`python dataset.py <out> [train set]` reads data/tasks/{train set,eval}.jsonl; the training rows are shuffled with seed 0.
"""

import json
import random
import sys
from pathlib import Path

from datasets import Dataset, DatasetDict

TASKS = Path(__file__).parents[1] / "data" / "tasks"
# In-training eval: this many held-out tasks per training set, spread over reference-proof length (92 is all).
EVAL_TASKS = {"train_rl": 48, "train_mixed": 92}


def main(out: str, train_set: str = "train_rl") -> None:
    splits = {}
    for source, split in ((train_set, "train"), ("eval", "test")):
        tasks = [json.loads(line) for line in (TASKS / f"{source}.jsonl").read_text().splitlines()]
        if split == "train":
            random.Random(0).shuffle(tasks)
        else:
            tasks.sort(key=lambda task: (task["reference_lines"], task["id"]))
            count = EVAL_TASKS[train_set]
            tasks = [tasks[i * len(tasks) // count] for i in range(count)]
        splits[split] = Dataset.from_list(
            [
                {
                    "prompt": [{"role": "user", "content": task["prompt"]}],
                    "statement": task["statement"],
                    "target": task["target"],
                    "assumed": task["assumed"],
                }
                for task in tasks
            ]
        )
    DatasetDict(splits).save_to_disk(out)
    print({split: len(rows) for split, rows in splits.items()})  # noqa: T201


if __name__ == "__main__":
    main(*sys.argv[1:])
