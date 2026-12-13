"""Halo's environmental GRPO with the `lean` environment registered: takes a config like the stock script."""

import lean_environment  # noqa: F401 - registers the environment

from halo.entrypoints.script import with_distributed_teardown
from scripts.training.grpo.environmental import main

with_distributed_teardown(main)()
