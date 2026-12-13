"""The `lean` environment: an episode proves one theorem and reads Lean's answer until the file verifies.

Importing the module registers it. A context carries `statement`, `target` and `assumed` (data/tasks).
"""

import asyncio
from typing import Any

from verify import verify

from halo.environments.episodes.episode_keys import COMPLETED_KEY, CONTEXT_KEY
from halo.environments.episodes.episode_scoring import EpisodeGrade
from halo.environments.episodes.messages import StepOutcome, Trajectory
from halo.environments.protocols.native_tool_use import AsyncNativeToolUseEnvironment
from halo.environments.registry import register_environment
from halo.environments.tools.definitions import NativeTool, NativeToolRegistry, ToolParameter

SYSTEM_PROMPT = (
    "You prove Lean 4 theorems. There is no Mathlib: only core Lean is available, and you cannot import anything. "
    "Keep every definition and theorem statement unchanged; you may add helper lemmas. Axioms and native_decide are "
    "refused. Call check_proof with the complete file; read the errors and try again until it answers VERIFIED."
)
FEEDBACK_CHARS = 4000


class LeanEnvironment(AsyncNativeToolUseEnvironment):
    DEFAULT_MAX_TURNS = 8
    DEFAULT_TOOL_SUCCESS_REWARD = 0.0
    DEFAULT_TOOL_ERROR_PENALTY = 0.0

    def __init__(self, **kwargs):
        tool = NativeTool(
            name="check_proof",
            description="Compile a complete Lean file and check that it proves the target theorem.",
            parameters=[ToolParameter(name="code", type="string", description="The complete Lean file.")],
            async_handler=self._check_proof,
        )
        super().__init__(tool_registry=NativeToolRegistry().register(tool), system_prompt=SYSTEM_PROMPT, **kwargs)

    async def _check_proof(self, code: str) -> str:
        info = self.active_trajectory().info
        context = info[CONTEXT_KEY]
        solved, feedback = await asyncio.to_thread(
            verify, context["statement"], code, context["target"], tuple(context["assumed"])
        )
        info["checks"] = info.get("checks", 0) + 1
        if solved:
            info["solved"] = True
        return feedback[:FEEDBACK_CHARS]

    async def _step_single_async(
        self, trajectory: Trajectory, action: str, context: dict[str, Any] | None = None
    ) -> StepOutcome:
        outcome = await super()._step_single_async(trajectory, action, context)
        if not trajectory.info.get("solved"):
            return outcome
        trajectory.info[COMPLETED_KEY] = True
        return StepOutcome(trajectory=trajectory, reward=outcome.reward, done=True, truncated=False, info=outcome.info)

    def _grade_episode(self, trajectory: Trajectory, context: dict[str, Any] | None = None) -> EpisodeGrade:
        return EpisodeGrade(1.0 if trajectory.info.get("solved") else 0.0)

    def rollout_metrics(self, trajectory: Trajectory) -> dict[str, float]:
        return super().rollout_metrics(trajectory) | {
            "outcome/solved": float(bool(trajectory.info.get("solved"))),
            "episode/proof_checks": float(trajectory.info.get("checks", 0)),
        }


register_environment("lean", lambda env_config: LeanEnvironment(**env_config))
