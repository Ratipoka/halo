"""Checks a Lean submission against its statement file with the `lean` on PATH.

`python verify.py` runs every file under data/examples/proofs as a submission.
Model-written Lean can run code while it compiles: run this on a disposable machine.
"""
# ruff: noqa: T201

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EXAMPLES = Path(__file__).resolve().parent.parent / "data" / "examples"
CHECKER = Path(__file__).resolve().parent / "Check.lean"
TIMEOUT_SECONDS = 120
# Metaprogramming and foreign code could add unchecked declarations or fake a result.
FORBIDDEN = re.compile(
    r"#eval|\b(import|elab|elab_rules|macro|macro_rules|syntax|run_cmd|run_elab|run_meta|by_elab|initialize|"
    r"builtin_initialize|implemented_by|extern|unsafe|skipKernelTC|addDecl)\b"
)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)
# A command starts in column 0; these words there continue the one above.
COMMAND = re.compile(r"^(?=(?!where\b|deriving\b|termination_by\b|decreasing_by\b)[A-Za-z@#])", re.MULTILINE)


def definitions(source: str) -> list[str]:
    """Every definition of `source`, without comments, termination clauses and layout."""
    blocks = []
    for block in COMMAND.split(COMMENT.sub("", source)):
        if re.match(r"(@\[[^\]]*\]\s*)?(def|structure|inductive|abbrev|instance)\b", block):
            body = re.split(r"^\s*(?:termination_by|decreasing_by)\b", block, flags=re.MULTILINE)[0]
            blocks.append(" ".join(body.split()))
    return blocks


def run(command: list[str], folder: str) -> tuple[int, str]:
    try:
        done = subprocess.run(
            command,
            cwd=folder,
            capture_output=True,
            text=True,
            timeout=TIMEOUT_SECONDS,
            env=os.environ | {"LEAN_PATH": folder},
        )
    except subprocess.TimeoutExpired:
        return 1, f"Lean timed out after {TIMEOUT_SECONDS} s"
    return done.returncode, done.stdout + done.stderr


def verify(statement: str, submission: str, target: str = "", assumed: tuple[str, ...] = ()) -> tuple[bool, str]:
    """Returns (solved, feedback): Lean's errors or the reason the submission is refused.

    With a `target`, only it must be proved, and it may rest on the `assumed` theorems.
    """
    code = COMMENT.sub("", submission)
    if found := FORBIDDEN.search(code):
        return False, f"`{found.group(0)}` is not allowed in a submission"
    with tempfile.TemporaryDirectory() as folder:
        for name, source in (("Spec", statement), ("Cand", submission)):
            Path(folder, f"{name}.lean").write_text(source)
        # Lean's own output comes back first: a file of `#check` lines is how a model looks names up.
        status, output = run(["lean", "-o", "Cand.olean", "Cand.lean"], folder)
        if status:
            return False, output
        changed = [d for d in definitions(statement) if d not in definitions(submission)]
        if changed:
            return False, output + "these definitions must be kept unchanged:\n" + "\n".join(changed)
        status, spec_output = run(["lean", "-o", "Spec.olean", "Spec.lean"], folder)
        if status:
            raise RuntimeError(f"the statement file does not compile:\n{spec_output}")
        goals = [target, *assumed] if target else []
        status, report = run(["lean", "--run", str(CHECKER), *goals], folder)
        if status:
            return False, output + report
    return True, "VERIFIED"


def main() -> None:
    proofs = sorted((EXAMPLES / "proofs").glob("*.lean"))

    def check(proof: Path) -> tuple[str, bool, str]:
        statement = (EXAMPLES / "statements" / proof.name).read_text()
        return proof.name, *verify(statement, proof.read_text())

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(check, proofs))
    failures = [(name, feedback) for name, solved, feedback in results if not solved]
    for name, feedback in failures:
        print(f"--- {name}\n{feedback[:1500]}")
    print(f"{len(results) - len(failures)}/{len(results)} reference proofs verified")
    sys.exit(bool(failures))


if __name__ == "__main__":
    main()
