"""Shared helpers for FA-4 standalone CPU benchmark execution."""
from __future__ import annotations

import os
for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "4")

import resource
import sys
import time
import tracemalloc
from pathlib import Path
from typing import Any, Callable

FA_LEAN_ROOT = Path(__file__).resolve().parents[1]


def rss_mib() -> float:
    """Return current process high-water resident set size in MiB."""
    return float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / 1024.0


def timed_traced_call(fn: Callable[[], Any]) -> tuple[Any, float, float]:
    """Run ``fn`` and return ``(result, elapsed_sec, traced_peak_mib)``."""
    tracemalloc.start()
    t0 = time.perf_counter()
    try:
        res = fn()
        _, peak_bytes = tracemalloc.get_traced_memory()
    finally:
        elapsed = time.perf_counter() - t0
        tracemalloc.stop()
    return res, float(elapsed), float(peak_bytes) / (1024.0 * 1024.0)


def write_and_record_benchmark(**kwargs: Any) -> dict[str, Any]:
    """Fallback stub when sci_ledger is unavailable in standalone archives."""
    raise RuntimeError("sci_ledger recording is studio-only; run with --dry-run in standalone environments.")
