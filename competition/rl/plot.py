"""The RL curve of a run, from the CSV `curve.py` prints: `python plot.py curve.csv out.png [held-out count] [step:share ...]`; the pairs are a second, separately measured
evaluation (its own base point), drawn as its own series."""

import csv
import sys

import matplotlib.pyplot as plt

# The base model on the 48 in-training eval tasks (run goedel-lean-4, before any update).
BASE_SOLVED = 19 / 48


def main(source: str, out: str, held_out: str = "48", *confirm: str) -> None:
    with open(source) as file:
        rows = list(csv.DictReader(file))
    train = [(int(r["step"]), float(r["solved"])) for r in rows if r["split"] == "train"]
    evals = [(int(r["step"]), float(r["solved"])) for r in rows if r["split"] == "eval"]
    if evals[0][0] != 0:
        evals.insert(0, (0, BASE_SOLVED))

    figure, axes = plt.subplots(figsize=(8, 4.5), dpi=150)
    steps, solved = zip(*train, strict=True)
    axes.plot(steps, solved, "o", color="#9db8d9", markersize=4, label="training attempts, per step")
    window = 5
    if len(solved) >= window:
        means = [sum(solved[i - window + 1 : i + 1]) / window for i in range(window - 1, len(solved))]
        axes.plot(steps[window - 1 :], means, color="#1f5aa6", linewidth=2, label=f"training, {window}-step mean")
    axes.plot(*zip(*evals, strict=True), "s-", color="#c2571a", linewidth=2, label=f"held-out theorems ({held_out}), in-training eval")
    if confirm:
        points = [(int(step), float(share)) for step, share in (pair.split(":") for pair in confirm)]
        axes.plot(*zip(*points, strict=True), "D--", color="#2a7f4f", label="same theorems, confirmation eval")
        for step, share in points:
            axes.annotate(f"{share:.1%}", (step, share), textcoords="offset points", xytext=(0, 8), ha="center")
    axes.set_xlabel("optimizer step (64 proof attempts each)")
    axes.set_ylabel("share proved")
    axes.set_ylim(0, 1)
    axes.grid(alpha=0.25)
    axes.legend(frameon=False, loc="upper left")
    figure.tight_layout()
    figure.savefig(out)


if __name__ == "__main__":
    main(*sys.argv[1:])
