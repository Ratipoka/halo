"""CPU check of everything the training run needs before a GPU is rented: config, template, environment.

Run inside the Modal image by `modal run competition/modal_image.py::check`.
"""
# ruff: noqa: T201

import asyncio
import json
import sys
from pathlib import Path

import lean_environment  # noqa: F401 - registers the environment
from transformers import AutoTokenizer
from trl import GRPOConfig

from halo.configs.grpo_environmental import AsyncRolloutConfig, EnvironmentalGRPOScriptArguments, EnvironmentConfig
from halo.configs.parallelism_arguments import ParallelismArguments
from halo.configs.parser import HaloArgumentParser
from halo.configs.script_arguments import ModelArguments
from halo.distributed.parallelism_config import ParallelismConfig
from halo.entrypoints.data_setup import load_script_datasets
from halo.environments.registry import build_environment


async def main(config: str) -> None:
    parser = HaloArgumentParser(
        (
            EnvironmentalGRPOScriptArguments,
            EnvironmentConfig,
            AsyncRolloutConfig,
            GRPOConfig,
            ModelArguments,
            ParallelismArguments,
        )
    )
    sys.argv = ["check", config, "--output_dir=/tmp/check", "--use_cpu=True"]
    args, env_config, _, _, model, _ = parser.parse_dict(parser.load_values())
    env = build_environment(env_config.environment_type, env_config.to_env_config())

    tokenizer = AutoTokenizer.from_pretrained(model.model_name_or_path, revision=model.model_revision)
    data, _ = load_script_datasets(
        args, ParallelismConfig(), conversation_field="prompt", conversation_knob="prompt_field"
    )
    rows = data["train"].to_list()
    text = tokenizer.apply_chat_template(
        [{"role": "system", "content": env.system_prompt}, *rows[0]["prompt"]],
        tools=env.get_tools_schema(),
        chat_template=Path("/workspace", args.chat_template).read_text(),
        tokenize=False,
        add_generation_prompt=True,
    )
    print(f"{len(rows)} training rows; first prompt {len(tokenizer(text)['input_ids'])} tokens")

    # A file-level proof must earn 1 through the tool, the untouched statement 0.
    proofs = Path("/root/competition/data/examples/proofs")
    tasks = Path("/root/competition/data/tasks/train.jsonl").read_text().splitlines()
    row = next(r for r in map(json.loads, tasks) if r["target"] == "euclidGcd_dvd_left")
    for code, expected in ((proofs.joinpath("06-euclid-gcd.lean").read_text(), 1.0), (row["statement"], 0.0)):
        ids, _ = await env.reset_async([row["prompt"]], [row])
        call = {"id": "c", "type": "function"}
        call["function"] = {"name": "check_proof", "arguments": json.dumps({"code": code})}
        step = (await env.step_async(ids, [""], [{"tool_calls": [call]}]))[0]
        if not step.done:
            step = (await env.step_async(ids, ["I give up."], [{}]))[0]
        grade = env._grade_episode(env.get_trajectories(ids)[0]).objective
        print(f"grade {grade}, expected {expected}; tool said: {step.info.get('step_tool_calls')}")
        if grade != expected:
            raise AssertionError("the environment graded a known episode wrongly")


if __name__ == "__main__":
    asyncio.run(main(sys.argv[1]))
