"""One proving task per theorem of the statement files, split into training and evaluation by file.

`python tasks.py` writes data/tasks/train.jsonl and data/tasks/eval.jsonl.
"""
# ruff: noqa: T201

import hashlib
import json
import re

from verify import COMMENT, EXAMPLES

OUTPUT = EXAMPLES.parent / "tasks"
# One file in EVAL_SHARE goes to evaluation, chosen by the hash of its name.
EVAL_SHARE = 5
THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?theorem\s+([^\s({\[:]+)", re.MULTILINE)


def prompt(statement: str, target: str, assumed: list[str]) -> str:
    usable = ", ".join(f"`{name}`" for name in assumed) if assumed else "none"
    return (
        f"Prove the theorem `{target}` of the file below, and any termination argument it depends on. The other "
        "theorems may stay `sorry`. You may use the theorems stated before it even though their proofs are "
        f"missing ({usable}); you may not use the ones after it. Submit the complete file.\n\n"
        f"```lean\n{statement}```"
    )


def build() -> dict[str, list[dict]]:
    splits: dict[str, list[dict]] = {"train": [], "eval": []}
    for path in sorted((EXAMPLES / "statements").glob("*.lean")):
        statement = path.read_text()
        split = "eval" if int(hashlib.sha256(path.name.encode()).hexdigest(), 16) % EVAL_SHARE == 0 else "train"
        names = THEOREM.findall(COMMENT.sub("", statement))
        lines = len((EXAMPLES / "proofs" / path.name).read_text().splitlines()) - len(statement.splitlines())
        for index, target in enumerate(names):
            splits[split].append(
                {
                    "id": f"{path.stem}::{target}",
                    "prompt": prompt(statement, target, names[:index]),
                    "statement": statement,
                    "target": target,
                    "assumed": names[:index],
                    # A difficulty proxy: the lines the reference proofs of the whole file add.
                    "reference_lines": lines,
                }
            )
    return splits


def main() -> None:
    OUTPUT.mkdir(exist_ok=True)
    for split, tasks in build().items():
        (OUTPUT / f"{split}.jsonl").write_text("".join(json.dumps(task) + "\n" for task in tasks))
        print(split, len(tasks), "tasks from", len({t["id"].split("::")[0] for t in tasks}), "files")


if __name__ == "__main__":
    main()
