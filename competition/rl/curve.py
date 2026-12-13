"""The metrics of a training run's log as CSV: one row per training step and per evaluation.

`python curve.py <job log> [...]` prints `run,step,split,solved,generation_tokens,turns,step_time`.
"""
# ruff: noqa: T201

import ast
import re
import sys
from pathlib import Path


def main(logs: list[str]) -> None:
    print("run,step,split,solved,generation_tokens,turns,step_time")
    for log in logs:
        step = 0
        for match in re.finditer(r"\{'(?:loss|eval_loss)'.*\}", Path(log).read_text()):
            row = ast.literal_eval(match[0])
            split = "eval" if "eval_loss" in row else "train"
            step += split == "train"
            key = "eval_" if split == "eval" else ""
            values = (row.get(key + name, "") for name in ("outcome/solved", "episode/generation_tokens"))
            print(
                Path(log).stem,
                step,
                split,
                *values,
                row.get(key + "episode/turns", ""),
                row.get("step_time", ""),
                sep=",",
            )


if __name__ == "__main__":
    main(sys.argv[1:])
