"""Multi-turn proving baseline against an OpenAI-compatible server (llama-server, vLLM).

The model submits whole files through one tool and reads Lean's errors until a file verifies.
`python prove.py --base-url http://localhost:8080/v1 --tasks ../data/tasks/eval.jsonl --out run.jsonl`
"""
# ruff: noqa: T201

import argparse
import json
import re
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

from verify import verify

SYSTEM = (
    "You prove Lean 4 theorems. There is no Mathlib: only core Lean is available, and you cannot import anything. "
    "Keep every definition and theorem statement unchanged; you may add helper lemmas. Axioms and native_decide are "
    "refused. Call check_proof with the complete file; read the errors and try again until it answers VERIFIED."
)
TOOL = {
    "type": "function",
    "function": {
        "name": "check_proof",
        "description": "Compile a complete Lean file and check that it proves every statement.",
        "parameters": {
            "type": "object",
            "properties": {"code": {"type": "string", "description": "The complete Lean file."}},
            "required": ["code"],
        },
    },
}
FEEDBACK_CHARS = 4000


def chat(args: argparse.Namespace, messages: list[dict], seed: int | None) -> dict:
    body = {
        "model": args.model,
        "messages": messages,
        "tools": [TOOL],
        "temperature": args.temperature,
        "max_tokens": args.max_tokens,
    }
    if seed is not None:
        body["seed"] = seed
    request = urllib.request.Request(
        f"{args.base_url}/chat/completions",
        data=json.dumps(body).encode(),
        headers={"Content-Type": "application/json"},
    )
    with urllib.request.urlopen(request, timeout=args.request_timeout) as response:
        return json.load(response)


def submitted_code(message: dict) -> str | None:
    """The file of the reply's tool call, or of its last Lean code block when it made none."""
    for call in message.get("tool_calls") or []:
        try:
            return json.loads(call["function"]["arguments"])["code"]
        except (json.JSONDecodeError, KeyError, TypeError):
            return None
    blocks = re.findall(r"```lean4?\n(.*?)```", message.get("content") or "", re.DOTALL)
    return blocks[-1] if blocks else None


def drop_old_turns(messages: list[dict]) -> list[dict]:
    """The system prompt, the statement and the newer half of the turns, each kept with its replies."""
    turns = [i for i, m in enumerate(messages) if m["role"] == "assistant"]
    return messages[:2] + messages[turns[(len(turns) + 1) // 2] :] if len(turns) > 1 else messages


def attempt(args: argparse.Namespace, task: dict, sample: int) -> dict:
    statement = task["statement"]
    # Attempts differ by their seed: one shared seed would repeat the same attempt.
    seed = None if args.seed is None else args.seed * 1000 + sample
    messages = [{"role": "system", "content": SYSTEM}, {"role": "user", "content": task["prompt"]}]
    episode = {"problem": task["id"], "sample": sample, "solved": False, "turns": 0, "tokens": 0, "error": None}
    # `messages` is what the server sees; the transcript keeps every turn.
    transcript = list(messages)
    try:
        for turn in range(1, args.max_turns + 1):
            try:
                reply = chat(args, messages, seed)
            except urllib.error.HTTPError as error:
                # llama-server answers 500 when a reply runs out of tokens inside its tool call: sample again.
                body = error.read().decode(errors="replace")
                if error.code != 500 or "parse tool call" not in body:
                    episode["error"] = f"HTTP {error.code}: {body[:500]}"
                    break
                episode["turns"] = turn
                continue
            message = reply["choices"][0]["message"]
            # Returned whole: the reasoning field must go back with its turn.
            messages.append(message)
            transcript.append(message)
            start = len(messages)
            episode["turns"] = turn
            episode["tokens"] += reply.get("usage", {}).get("completion_tokens", 0)
            code = submitted_code(message)
            if code is None:
                solved, feedback = False, "No file received. Call check_proof with the complete Lean file."
            else:
                solved, feedback = verify(statement, code, task["target"], tuple(task["assumed"]))
            calls = message.get("tool_calls") or []
            if calls:
                for index, call in enumerate(calls):
                    content = feedback[:FEEDBACK_CHARS] if index == 0 else "One call per turn."
                    messages.append({"role": "tool", "tool_call_id": call["id"], "content": content})
            else:
                messages.append({"role": "user", "content": feedback[:FEEDBACK_CHARS]})
            transcript += messages[start:]
            usage = reply.get("usage", {})
            used = usage.get("prompt_tokens", 0) + usage.get("completion_tokens", 0)
            if used > args.context - args.max_tokens:
                messages = drop_old_turns(messages)
            if solved:
                episode["solved"] = True
                break
            if args.episode_tokens and episode["tokens"] >= args.episode_tokens:
                break
    except (urllib.error.URLError, TimeoutError) as error:
        episode["error"] = str(error)
    return episode | {"messages": transcript}


def select(args: argparse.Namespace) -> list[dict]:
    """The tasks of `--tasks`, optionally `--spread` of them evenly across difficulty, easiest first."""
    tasks = [json.loads(line) for line in args.tasks.read_text().splitlines()]
    tasks.sort(key=lambda t: (t["reference_lines"], t["id"]))
    if args.spread:
        tasks = [tasks[i * len(tasks) // args.spread] for i in range(min(args.spread, len(tasks)))]
    return tasks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-url", default="http://localhost:8080/v1")
    parser.add_argument("--model", default="local", help="name the server serves")
    parser.add_argument("--tasks", type=Path, required=True, help="JSONL written by tasks.py")
    parser.add_argument("--spread", type=int, help="N tasks spread evenly across difficulty")
    parser.add_argument("--out", type=Path, required=True, help="JSONL, one transcript per episode")
    parser.add_argument("--by-round", action="store_true")
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--concurrency", type=int, default=2)
    parser.add_argument("--max-turns", type=int, default=40)
    parser.add_argument("--context", type=int, default=64000, help="tokens the server holds per episode")
    parser.add_argument("--max-tokens", type=int, default=12000, help="per turn, reasoning included")
    parser.add_argument("--episode-tokens", type=int, help="end an episode once it has generated this many")
    parser.add_argument("--temperature", type=float, default=0.7)
    parser.add_argument("--seed", type=int, help="sampling seed of the run; unset: the server draws")
    parser.add_argument("--request-timeout", type=float, default=1800)
    args = parser.parse_args()

    solved = errors = done = 0
    tasks = select(args)
    with args.out.open("w") as out, ThreadPoolExecutor(args.concurrency) as pool:
        jobs = [(t, s) for t in tasks for s in range(args.samples)]
        if args.by_round:  # every task once before any second attempt, so a cut run still covers them all
            jobs.sort(key=lambda job: job[1])
        episodes = [pool.submit(attempt, args, t, s) for t, s in jobs]
        for future in as_completed(episodes):
            episode = future.result()
            out.write(json.dumps(episode) + "\n")
            out.flush()
            done += 1
            solved += episode["solved"]
            errors += episode["error"] is not None
            status = "solved" if episode["solved"] else episode["error"] or "failed"
            print(
                f"[{done}/{len(episodes)}] {episode['problem']}: {status} "
                f"({episode['turns']} turns, {episode['tokens']} tokens)",
                flush=True,
            )
    print(f"solved {solved}/{done}, of which {errors} ended on a server error")


if __name__ == "__main__":
    main()
