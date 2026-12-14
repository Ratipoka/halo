"""Run 2's training tasks: those the base model both proved and failed in the 8-attempt mining pass.

`python select_mixed.py` reads notes/baselines/full-mine-{h200,b200}.jsonl.gz and rewrites
data/tasks/mining8.jsonl (attempts and proofs per training task) and data/tasks/train_mixed.jsonl.
"""
# ruff: noqa: T201

import collections
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).parents[1]
TASKS = ROOT / "data" / "tasks"


def main() -> None:
    proved = collections.defaultdict(list)
    for gpu in ("h200", "b200"):
        with gzip.open(ROOT / "notes" / "baselines" / f"full-mine-{gpu}.jsonl.gz", "rt") as file:
            for line in file:
                attempt = json.loads(line)
                proved[attempt["problem"]].append(attempt["solved"])
    lines = (TASKS / "train.jsonl").read_text().splitlines()
    ids = [json.loads(line)["id"] for line in lines]
    counts = [{"id": i, "attempts": len(proved[i]), "solved": sum(proved[i])} for i in ids]
    (TASKS / "mining8.jsonl").write_text("".join(json.dumps(row) + "\n" for row in counts))
    mixed = [line for line, row in zip(lines, counts, strict=True) if 0 < row["solved"] < row["attempts"]]
    (TASKS / "train_mixed.jsonl").write_text("".join(line + "\n" for line in mixed))
    print(f"{len(mixed)} of {len(lines)} training tasks are mixed")


if __name__ == "__main__":
    main()
