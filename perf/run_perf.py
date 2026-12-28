#!/usr/bin/env python3
"""Performance benchmark suite for metamath and compatible clones.

Zero external dependencies (Python 3.10+ standard library only). Supports:
- Single-binary baseline runs with wall time, CPU time, and peak RSS.
- Interleaved A/B head-to-head comparisons across two or more binaries.
- Saving JSON baselines and offline diffing between saved reports.
- CSV export and filtering by suite, category, or regex.
"""

from __future__ import annotations

import argparse
import csv
import dataclasses
import datetime
import json
import math
import os
import platform
import re
import shlex
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

PERF_DIR = Path(__file__).resolve().parent
REPO_ROOT = PERF_DIR.parent
DEFAULT_CACHE_DIR = PERF_DIR / ".cache"
SCHEMA_VERSION = 1

if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import synthetic  # noqa: E402

HTML_ISET_LABELS = (
    "wi", "wceq", "ax-1", "ax-mp", "df-bi", "id", "a1i", "mp2", "alrimiv",
)
HTML_SET_LABELS = (
    "wi", "wceq", "ax-1", "ax-mp", "df-bi", "id", "a1i", "mp2", "alrimiv", "2p2e4",
)

SUITE_ORDER = ("core", "quick", "standard", "full", "long")
CATEGORIES = ("parse", "verify", "markup", "query", "compress", "write", "pa", "html")

DEFAULT_RUNS = 3
DEFAULT_WARMUP = 1
DEFAULT_TIMEOUT_S = 120.0
LONG_DEFAULT_RUNS = 1
LONG_DEFAULT_WARMUP = 0
LONG_DEFAULT_TIMEOUT_S = 3600.0


@dataclasses.dataclass(frozen=True)
class BenchmarkSpec:
    name: str
    category: str
    suites: Tuple[str, ...]
    db: str
    commands: str
    description: str
    expect_substrings: Tuple[str, ...] = ()
    expect_files: Tuple[str, ...] = ()
    timeout_s: Optional[float] = None


def _html_cmds(labels: Sequence[str]) -> str:
    return "".join(f"show statement {lab}/html\n" for lab in labels)


BENCHMARKS: Tuple[BenchmarkSpec, ...] = (
    # --- core: self-contained, zero external DB downloads required ---
    BenchmarkSpec(
        name="parse_synth",
        category="parse",
        suites=("core", "quick", "standard", "full"),
        db="synth_large.mm",
        commands="",
        description="Read and parse synthetic 4000-theorem database",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="verify_synth",
        category="verify",
        suites=("core", "quick", "standard", "full"),
        db="synth_large.mm",
        commands="verify proof *\n",
        description="Verify all proofs in synthetic 4000-theorem database",
        expect_substrings=("All proofs in the database were verified",),
    ),
    BenchmarkSpec(
        name="compress_synth",
        category="compress",
        suites=("core", "quick", "standard", "full"),
        db="synth_medium.mm",
        commands="save proof * /compressed\n",
        description="Compress all proofs in synthetic 600-theorem database",
        expect_substrings=("reformatted and saved internally",),
    ),
    BenchmarkSpec(
        name="write_synth",
        category="write",
        suites=("core", "quick", "standard", "full"),
        db="synth_large.mm",
        commands="write source out.mm /rewrap\n",
        description="Rewrap and write synthetic 4000-theorem database",
        expect_substrings=("source statement(s) were written",),
        expect_files=("out.mm",),
    ),
    BenchmarkSpec(
        name="pa_unify_big_unifier",
        category="pa",
        suites=("core", "quick", "standard", "full"),
        db="tests/big-unifier.mm",
        commands="prove theorem1\ndelete floating_hypotheses\nunify all\n_exit_pa\n",
        description="Proof Assistant unification stress test (big-unifier.mm)",
        expect_substrings=("Exiting the Proof Assistant",),
    ),
    # --- quick: adds fast real-DB benchmarks (ql.mm, nf.mm, iset.mm) ---
    BenchmarkSpec(
        name="verify_ql",
        category="verify",
        suites=("quick", "standard", "full"),
        db="ql.mm",
        commands="verify proof *\n",
        description="Verify all proofs in ql.mm",
        expect_substrings=("All proofs in the database were verified",),
    ),
    BenchmarkSpec(
        name="verify_nf",
        category="verify",
        suites=("quick", "standard", "full"),
        db="nf.mm",
        commands="verify proof *\n",
        description="Verify all proofs in nf.mm",
        expect_substrings=("All proofs in the database were verified",),
    ),
    BenchmarkSpec(
        name="parse_iset",
        category="parse",
        suites=("quick", "standard", "full"),
        db="iset.mm",
        commands="",
        description="Read and parse iset.mm",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="verify_iset",
        category="verify",
        suites=("quick", "standard", "full"),
        db="iset.mm",
        commands="verify proof *\n",
        description="Verify all proofs in iset.mm",
        expect_substrings=("All proofs in the database were verified",),
    ),
    BenchmarkSpec(
        name="markup_iset",
        category="markup",
        suites=("quick", "standard", "full"),
        db="iset.mm",
        commands="verify markup *\n",
        description="Verify comment markup in iset.mm",
        expect_substrings=("Checking statement comments...", "No errors were found."),
    ),
    BenchmarkSpec(
        name="search_iset",
        category="query",
        suites=("quick", "standard", "full"),
        db="iset.mm",
        commands='search * "( ph -> ( ps ->" /all\n',
        description="Pattern search across iset.mm",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="trace_ql",
        category="query",
        suites=("quick", "standard", "full"),
        db="ql.mm",
        commands="show trace_back * /count_steps\n",
        description="Full traceback step count on ql.mm",
        expect_substrings=("The proof would have",),
    ),
    BenchmarkSpec(
        name="compress_ql",
        category="compress",
        suites=("quick", "standard", "full"),
        db="ql.mm",
        commands="save proof * /compressed\n",
        description="Compress all proofs in ql.mm",
        expect_substrings=("reformatted and saved internally",),
    ),
    BenchmarkSpec(
        name="write_rewrap_nf",
        category="write",
        suites=("quick", "standard", "full"),
        db="nf.mm",
        commands="write source out.mm /rewrap\n",
        description="Rewrap and write nf.mm",
        expect_substrings=("source statement(s) were written",),
        expect_files=("out.mm",),
    ),
    BenchmarkSpec(
        name="html_iset",
        category="html",
        suites=("quick", "standard", "full"),
        db="iset.mm",
        commands=_html_cmds(HTML_ISET_LABELS),
        description="Render 9 HTML statement pages from iset.mm",
        expect_files=("wi.html", "ax-1.html", "mp2.html", "alrimiv.html"),
    ),
    BenchmarkSpec(
        name="minimize_all_ql",
        category="pa",
        suites=("quick", "standard", "full"),
        db="ql.mm",
        commands="minimize_all * /allow * /no_new ax-* /brief\n",
        description="Built-in MINIMIZE_ALL * across all theorems in ql.mm",
        expect_substrings=("MINIMIZE_ALL: checked ",),
    ),
    # --- standard: adds flagship set.mm benchmarks ---
    BenchmarkSpec(
        name="parse_set",
        category="parse",
        suites=("standard", "full"),
        db="set.mm",
        commands="",
        description="Read and parse set.mm",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="verify_set",
        category="verify",
        suites=("standard", "full"),
        db="set.mm",
        commands="verify proof *\n",
        description="Verify all proofs in set.mm",
        expect_substrings=("All proofs in the database were verified",),
    ),
    BenchmarkSpec(
        name="markup_set",
        category="markup",
        suites=("standard", "full"),
        db="set.mm",
        commands="verify markup *\n",
        description="Verify comment markup in set.mm",
        expect_substrings=("Checking statement comments...", "No errors were found."),
    ),
    BenchmarkSpec(
        name="search_set",
        category="query",
        suites=("standard", "full"),
        db="set.mm",
        commands='search * "( A e. B ->" /all\n',
        description="Pattern search across set.mm",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="write_set",
        category="write",
        suites=("standard", "full"),
        db="set.mm",
        commands="write source out.mm\n",
        description="Write set.mm without rewrapping",
        expect_substrings=("source statement(s) were written",),
        expect_files=("out.mm",),
    ),
    BenchmarkSpec(
        name="extract_set",
        category="write",
        suites=("standard", "full"),
        db="set.mm",
        commands="write source out.mm /extract 2p2e4\n",
        description="Extract self-contained 2p2e4 database from set.mm",
        expect_substrings=("Extracted ",),
        expect_files=("out.mm",),
    ),
    BenchmarkSpec(
        name="html_set",
        category="html",
        suites=("standard", "full"),
        db="set.mm",
        commands=_html_cmds(HTML_SET_LABELS),
        description="Render 10 HTML statement pages from set.mm",
        expect_files=("wi.html", "ax-1.html", "2p2e4.html"),
    ),
    BenchmarkSpec(
        name="pa_minimize_set",
        category="pa",
        suites=("standard", "full"),
        db="set.mm",
        commands="prove infpnlem2\nminimize_with *\n_exit_pa\n",
        description="Proof Assistant minimize_with * on infpnlem2 (set.mm)",
        expect_substrings=("Scanning forward through statements...", "Exiting the Proof Assistant"),
    ),
    BenchmarkSpec(
        name="minimize_all_nf",
        category="pa",
        suites=("standard", "full"),
        db="nf.mm",
        commands="minimize_all * /allow * /no_new ax-* /brief\n",
        description="Built-in MINIMIZE_ALL * across all theorems in nf.mm",
        expect_substrings=("MINIMIZE_ALL: checked ",),
    ),
    BenchmarkSpec(
        name="minimize_all_set_single",
        category="pa",
        suites=("standard", "full"),
        db="set.mm",
        commands="minimize_all * /with mp2 /allow * /no_new ax-* /dry_run /brief\n",
        description="Built-in MINIMIZE_ALL * /with mp2 dry run on set.mm",
        expect_substrings=("MINIMIZE_ALL: checked ",),
    ),
    # --- full: adds heavy stress cases ---
    BenchmarkSpec(
        name="write_rewrap_set",
        category="write",
        suites=("full",),
        db="set.mm",
        commands="write source out.mm /rewrap\n",
        description="Rewrap and write full set.mm",
        expect_substrings=("source statement(s) were written",),
        expect_files=("out.mm",),
    ),
    BenchmarkSpec(
        name="usage_nf",
        category="query",
        suites=("full",),
        db="nf.mm",
        commands="show usage *\n",
        description="Compute full usage cross-reference on nf.mm",
        expect_substrings=("bytes were read into the source buffer",),
    ),
    BenchmarkSpec(
        name="compress_nf",
        category="compress",
        suites=("full",),
        db="nf.mm",
        commands="save proof * /compressed\n",
        description="Compress all proofs in nf.mm",
        expect_substrings=("reformatted and saved internally",),
    ),
    BenchmarkSpec(
        name="pa_minimize_set_heavy",
        category="pa",
        suites=("full",),
        db="set.mm",
        commands="prove sqrt2irr\nminimize_with *\n_exit_pa\n",
        description="Proof Assistant minimize_with * on sqrt2irr (set.mm)",
        expect_substrings=("Scanning forward through statements...", "Exiting the Proof Assistant"),
    ),
    BenchmarkSpec(
        name="minimize_all_iset",
        category="pa",
        suites=("full",),
        db="iset.mm",
        commands="minimize_all * /allow * /no_new ax-* /dry_run /brief\n",
        description="Built-in MINIMIZE_ALL * dry run across all theorems in iset.mm",
        expect_substrings=("MINIMIZE_ALL: checked ",),
        timeout_s=600.0,
    ),
    # --- long: standalone multi-minute real-world stress tests ---
    BenchmarkSpec(
        name="pa_minimize_areacirc",
        category="pa",
        suites=("long",),
        db="set.mm",
        commands=(
            "prove areacirc\n"
            "minimize */allow */no_new ax-*\n"
            "save new /compressed\n"
            "write source out.mm /rewrap\n"
            "quit\n"
        ),
        description=(
            "Minimize areacirc (/allow * /no_new ax-*), save compressed, "
            "and rewrap set.mm"
        ),
        expect_substrings=(
            "Scanning forward through statements...",
            "has been saved internally.",
            "source statement(s) were written.",
            "Exiting the Proof Assistant",
        ),
        expect_files=("out.mm",),
        timeout_s=LONG_DEFAULT_TIMEOUT_S,
    ),
    BenchmarkSpec(
        name="minimize_all_set_full",
        category="pa",
        suites=("long",),
        db="set.mm",
        commands=(
            "minimize_all * /allow * /no_new ax-* /brief /time\n"
            "write source out.mm /rewrap\n"
            "quit\n"
        ),
        description=(
            "Full-database wildcard MINIMIZE_ALL * across all 48,698 $p statements "
            "in set.mm (/allow * /no_new ax-*) and rewrap out.mm"
        ),
        expect_substrings=(
            "MINIMIZE_ALL: checked ",
            "source statement(s) were written.",
        ),
        expect_files=("out.mm",),
        timeout_s=LONG_DEFAULT_TIMEOUT_S,
    ),
)

BENCHMARK_BY_NAME: Dict[str, BenchmarkSpec] = {b.name: b for b in BENCHMARKS}


@dataclasses.dataclass
class BinarySpec:
    label: str
    command: str
    argv: List[str]
    version: str = "unknown"


@dataclasses.dataclass
class RunSample:
    wall_s: float
    user_s: float
    sys_s: float
    max_rss_kib: float
    returncode: int
    ok: bool
    reason: str = ""

    @property
    def cpu_s(self) -> float:
        return self.user_s + self.sys_s


def parse_binary_spec(raw: str, default_label: Optional[str] = None) -> BinarySpec:
    """Parse ``[label=]command`` into a resolved ``BinarySpec``."""
    if "=" in raw and not raw.startswith(("/", "./", "../")):
        label, cmd = raw.split("=", 1)
        label = label.strip()
        cmd = cmd.strip()
        if not label or not cmd:
            raise ValueError(f"invalid --bin spec {raw!r}: expected LABEL=CMD")
    else:
        cmd = raw.strip()
        label = default_label or ""

    argv = shlex.split(cmd)
    if not argv:
        raise ValueError(f"empty command in binary spec: {raw!r}")

    exe = argv[0]
    if "/" in exe:
        resolved = os.path.abspath(exe)
        if not (os.path.isfile(resolved) and os.access(resolved, os.X_OK)):
            raise FileNotFoundError(f"executable not found or not executable: {exe!r}")
        argv[0] = resolved
    else:
        resolved = shutil.which(exe)
        if not resolved:
            raise FileNotFoundError(f"executable not found on PATH: {exe!r}")
        argv[0] = resolved

    if not label:
        label = Path(argv[0]).name

    return BinarySpec(label=label, command=cmd, argv=argv)


def detect_version(spec: BinarySpec) -> str:
    """Query the binary's startup banner line for version metadata."""
    try:
        proc = subprocess.run(
            spec.argv,
            input="exit\n",
            text=True,
            capture_output=True,
            timeout=5,
        )
        for line in proc.stdout.splitlines():
            line = line.strip()
            if line:
                return line[:120]
    except Exception:
        pass
    return "unknown"


def resolve_db_path(
    db: str,
    db_dir: Optional[Path],
    synth_paths: Dict[str, Path],
) -> Optional[Path]:
    """Locate a benchmark's `.mm` file across synthetic cache and search dirs."""
    if db in synth_paths:
        return synth_paths[db]
    if db in synthetic.SYNTH_SPECS:
        return None
    if "/" in db:
        p = REPO_ROOT / db
        return p if p.is_file() else None
    candidates: List[Path] = []
    if db_dir is not None:
        candidates.append(db_dir / db)
    candidates.append(REPO_ROOT / db)
    candidates.append(REPO_ROOT / "set.mm" / db)
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def _maxrss_to_kib(ru_maxrss: int) -> float:
    # Linux reports KiB; macOS/Darwin reports bytes.
    if sys.platform == "darwin":
        return ru_maxrss / 1024.0
    return float(ru_maxrss)


def validate_run(
    spec: BenchmarkSpec,
    returncode: int,
    stdout_text: str,
    stderr_text: str,
    run_dir: Path,
    relaxed: bool = False,
    no_check: bool = False,
) -> Tuple[bool, str]:
    """Validate exit code, error markers, expected files, and output strings."""
    if no_check:
        return (returncode == 0, "" if returncode == 0 else f"exit code {returncode}")

    if returncode != 0:
        return (False, f"exit code {returncode}")

    combined = stdout_text + "\n" + stderr_text
    if "?BUG CHECK" in combined:
        return (False, "output contains ?BUG CHECK")
    if "?Error" in combined:
        return (False, "output contains ?Error")

    for fname in spec.expect_files:
        fpath = run_dir / fname
        if not fpath.is_file() or fpath.stat().st_size == 0:
            return (False, f"missing or empty expected file: {fname}")

    if not relaxed:
        for needle in spec.expect_substrings:
            if needle not in stdout_text:
                return (False, f"missing expected output: {needle!r}")

    return (True, "")


def run_single_invocation(
    binary: BinarySpec,
    spec: BenchmarkSpec,
    db_path: Path,
    timeout: float,
    relaxed: bool = False,
    no_check: bool = False,
) -> RunSample:
    """Execute one isolated benchmark invocation and measure wall/CPU/RSS."""
    script = "set scroll continuous\n" + spec.commands + "exit\n"
    with tempfile.TemporaryDirectory(prefix=f"mm_perf_{spec.name}_") as tmp:
        run_dir = Path(tmp)
        db_name = db_path.name
        os.symlink(db_path.resolve(), run_dir / db_name)

        stdin_path = run_dir / ".perf_in.txt"
        stdout_path = run_dir / ".perf_out.txt"
        stderr_path = run_dir / ".perf_err.txt"
        stdin_path.write_text(script, encoding="utf-8")

        timed_out = threading.Event()
        with (
            stdin_path.open("rb") as f_in,
            stdout_path.open("wb") as f_out,
            stderr_path.open("wb") as f_err,
        ):
            t0 = time.perf_counter()
            proc = subprocess.Popen(
                [*binary.argv, db_name],
                stdin=f_in,
                stdout=f_out,
                stderr=f_err,
                cwd=run_dir,
            )

            def _kill_on_timeout() -> None:
                timed_out.set()
                try:
                    proc.kill()
                except ProcessLookupError:
                    pass

            timer = threading.Timer(timeout, _kill_on_timeout)
            timer.daemon = True
            timer.start()
            try:
                _, status, rusage = os.wait4(proc.pid, 0)
            finally:
                timer.cancel()
            dt = time.perf_counter() - t0
            rc = os.waitstatus_to_exitcode(status)
            proc.returncode = rc

        if timed_out.is_set():
            return RunSample(
                wall_s=dt,
                user_s=rusage.ru_utime,
                sys_s=rusage.ru_stime,
                max_rss_kib=_maxrss_to_kib(rusage.ru_maxrss),
                returncode=rc,
                ok=False,
                reason=f"timeout after {timeout:.1f}s",
            )

        stdout_text = stdout_path.read_text(encoding="utf-8", errors="replace")
        stderr_text = stderr_path.read_text(encoding="utf-8", errors="replace")
        ok, reason = validate_run(
            spec,
            rc,
            stdout_text,
            stderr_text,
            run_dir,
            relaxed=relaxed,
            no_check=no_check,
        )
        return RunSample(
            wall_s=dt,
            user_s=rusage.ru_utime,
            sys_s=rusage.ru_stime,
            max_rss_kib=_maxrss_to_kib(rusage.ru_maxrss),
            returncode=rc,
            ok=ok,
            reason=reason,
        )


def geometric_mean(values: Sequence[float]) -> Optional[float]:
    positives = [v for v in values if v > 0.0 and math.isfinite(v)]
    if not positives:
        return None
    return math.exp(sum(math.log(v) for v in positives) / len(positives))


def summarize_samples(spec: BenchmarkSpec, samples: Sequence[RunSample]) -> dict:
    walls = [s.wall_s for s in samples]
    cpus = [s.cpu_s for s in samples]
    rss_mib = [s.max_rss_kib / 1024.0 for s in samples]
    failures = [s.reason for s in samples if not s.ok]
    return {
        "name": spec.name,
        "category": spec.category,
        "db": spec.db,
        "ok": all(s.ok for s in samples),
        "failure_reason": failures[0] if failures else "",
        "runs": len(samples),
        "wall_median_s": statistics.median(walls),
        "wall_mean_s": statistics.fmean(walls),
        "wall_min_s": min(walls),
        "wall_max_s": max(walls),
        "wall_stdev_s": statistics.stdev(walls) if len(walls) >= 2 else 0.0,
        "cpu_median_s": statistics.median(cpus),
        "rss_median_mib": statistics.median(rss_mib),
        "samples": [dataclasses.asdict(s) for s in samples],
    }


def _cpu_model() -> str:
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        for line in cpuinfo.read_text(encoding="utf-8", errors="ignore").splitlines():
            if line.lower().startswith("model name") and ":" in line:
                return line.split(":", 1)[1].strip()
    return platform.processor() or "unknown"


def _git_sha() -> str:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=REPO_ROOT,
            text=True,
            capture_output=True,
            timeout=5,
        )
        if proc.returncode == 0:
            return proc.stdout.strip()
    except Exception:
        pass
    return "unknown"


def collect_machine_info() -> dict:
    return {
        "os": platform.system(),
        "release": platform.release(),
        "arch": platform.machine(),
        "cpu_model": _cpu_model(),
        "cpu_count": os.cpu_count() or 1,
        "hostname": socket.gethostname(),
    }


def format_single_table(target: dict, specs: Sequence[BenchmarkSpec]) -> str:
    results = target["results"]
    header = (
        f"{'Benchmark':24s} {'Cat':8s} {'Wall(s)':>9s} {'±Stdev':>8s} "
        f"{'CPU(s)':>8s} {'RSS(MiB)':>9s}  {'Status'}"
    )
    sep = "-" * len(header)
    lines = [
        f"Target: {target['label']} ({target['command']})",
        f"Version: {target.get('version', 'unknown')}",
        sep,
        header,
        sep,
    ]
    for spec in specs:
        res = results.get(spec.name)
        if not res:
            continue
        status = "PASS" if res["ok"] else f"FAIL ({res['failure_reason']})"
        lines.append(
            f"{spec.name:24s} {spec.category:8s} "
            f"{res['wall_median_s']:9.3f} {res['wall_stdev_s']:8.3f} "
            f"{res['cpu_median_s']:8.3f} {res['rss_median_mib']:9.1f}  {status}"
        )
    lines.append(sep)
    return "\n".join(lines)


def format_comparison_table(
    base_label: str,
    base_results: Dict[str, dict],
    cand_label: str,
    cand_results: Dict[str, dict],
    ordered_names: Sequence[str],
) -> str:
    header = (
        f"{'Benchmark':24s} {'Cat':8s} "
        f"{'Base(s)':>8s} {'Cand(s)':>8s} {'Speedup':>8s} "
        f"{'BaseCPU':>8s} {'CandCPU':>8s} "
        f"{'BaseMiB':>8s} {'CandMiB':>8s} {'RSS x':>6s}"
    )
    sep = "-" * len(header)
    lines = [
        f"Comparison: {cand_label} vs {base_label} (Speedup > 1.00x means {cand_label} is faster; RSS x < 1.00x means less memory)",
        sep,
        header,
        sep,
    ]
    speedups_all: List[float] = []
    rss_ratios_all: List[float] = []
    by_cat_speedup: Dict[str, List[float]] = {}
    by_cat_rss: Dict[str, List[float]] = {}
    notes: List[str] = []

    for name in ordered_names:
        b = base_results.get(name)
        c = cand_results.get(name)
        if not b or not c:
            continue
        cat = b.get("category") or c.get("category") or ""
        bw, cw = b["wall_median_s"], c["wall_median_s"]
        bc, cc = b["cpu_median_s"], c["cpu_median_s"]
        br, cr = b["rss_median_mib"], c["rss_median_mib"]
        sp = (bw / cw) if cw > 0 else float("inf")
        rr = (cr / br) if br > 0 else float("inf")

        if b.get("ok") and c.get("ok"):
            speedups_all.append(sp)
            rss_ratios_all.append(rr)
            by_cat_speedup.setdefault(cat, []).append(sp)
            by_cat_rss.setdefault(cat, []).append(rr)
            flag = ""
        else:
            flag = " *"
            notes.append(
                f"  * {name}: base={'ok' if b.get('ok') else b.get('failure_reason')}, "
                f"cand={'ok' if c.get('ok') else c.get('failure_reason')}"
            )

        lines.append(
            f"{name:24s} {cat:8s} "
            f"{bw:8.3f} {cw:8.3f} {sp:7.2f}x "
            f"{bc:8.3f} {cc:8.3f} "
            f"{br:8.1f} {cr:8.1f} {rr:5.2f}x{flag}"
        )

    lines.append(sep)
    if by_cat_speedup:
        lines.append("Category geometric means:")
        for cat in CATEGORIES:
            if cat not in by_cat_speedup:
                continue
            gs = geometric_mean(by_cat_speedup[cat])
            gr = geometric_mean(by_cat_rss[cat])
            if gs is not None and gr is not None:
                lines.append(f"  {cat:10s} speedup {gs:6.2f}x   RSS {gr:5.2f}x")
    gs_all = geometric_mean(speedups_all)
    gr_all = geometric_mean(rss_ratios_all)
    if gs_all is not None and gr_all is not None:
        lines.append(
            f"Overall geometric mean ({len(speedups_all)} passed benchmark(s)): "
            f"speedup {gs_all:.2f}x, RSS {gr_all:.2f}x"
        )
    if notes:
        lines.append("Excluded from geometric means (validation failed):")
        lines.extend(notes)
    return "\n".join(lines)


def write_csv_report(path: Path, report: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "target",
        "command",
        "benchmark",
        "category",
        "db",
        "ok",
        "failure_reason",
        "runs",
        "wall_median_s",
        "wall_mean_s",
        "wall_min_s",
        "wall_max_s",
        "wall_stdev_s",
        "cpu_median_s",
        "rss_median_mib",
    ]
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        for target in report["targets"]:
            for res in target["results"].values():
                writer.writerow(
                    {
                        "target": target["label"],
                        "command": target["command"],
                        "benchmark": res["name"],
                        "category": res["category"],
                        "db": res["db"],
                        "ok": res["ok"],
                        "failure_reason": res["failure_reason"],
                        "runs": res["runs"],
                        "wall_median_s": f"{res['wall_median_s']:.6f}",
                        "wall_mean_s": f"{res['wall_mean_s']:.6f}",
                        "wall_min_s": f"{res['wall_min_s']:.6f}",
                        "wall_max_s": f"{res['wall_max_s']:.6f}",
                        "wall_stdev_s": f"{res['wall_stdev_s']:.6f}",
                        "cpu_median_s": f"{res['cpu_median_s']:.6f}",
                        "rss_median_mib": f"{res['rss_median_mib']:.3f}",
                    }
                )


def load_target_from_report(spec: str) -> Tuple[str, dict]:
    """Load ``path.json`` or ``path.json:label`` target dictionary."""
    label_filter: Optional[str] = None
    path_str = spec
    if ":" in spec and not Path(spec).exists():
        maybe_path, maybe_label = spec.rsplit(":", 1)
        if Path(maybe_path).is_file():
            path_str = maybe_path
            label_filter = maybe_label

    data = json.loads(Path(path_str).read_text(encoding="utf-8"))
    targets = data.get("targets") or []
    if not targets:
        raise ValueError(f"no targets found in {path_str}")
    if label_filter is None:
        return (f"{targets[0]['label']} ({Path(path_str).name})", targets[0])
    for t in targets:
        if t.get("label") == label_filter:
            return (f"{t['label']} ({Path(path_str).name})", t)
    available = ", ".join(t.get("label", "?") for t in targets)
    raise ValueError(f"label {label_filter!r} not found in {path_str} (available: {available})")


def select_benchmarks(
    suite: str,
    categories: Optional[Sequence[str]] = None,
    filter_regex: Optional[str] = None,
) -> List[BenchmarkSpec]:
    selected = [b for b in BENCHMARKS if suite in b.suites]
    if categories:
        cat_set = {c.strip() for c in categories if c.strip()}
        unknown = sorted(cat_set - set(CATEGORIES))
        if unknown:
            raise ValueError(
                f"unknown category(ies): {', '.join(unknown)} "
                f"(valid: {', '.join(CATEGORIES)})"
            )
        selected = [b for b in selected if b.category in cat_set]
    if filter_regex:
        pat = re.compile(filter_regex)
        selected = [b for b in selected if pat.search(b.name)]
    return selected


def resolve_run_settings(
    suite: str,
    runs: Optional[int],
    warmup: Optional[int],
) -> Tuple[int, int]:
    default_runs = LONG_DEFAULT_RUNS if suite == "long" else DEFAULT_RUNS
    default_warmup = LONG_DEFAULT_WARMUP if suite == "long" else DEFAULT_WARMUP
    return (
        default_runs if runs is None else runs,
        default_warmup if warmup is None else warmup,
    )


def resolve_timeout(spec: BenchmarkSpec, cli_timeout: Optional[float]) -> float:
    if cli_timeout is not None:
        return cli_timeout
    if spec.timeout_s is not None:
        return spec.timeout_s
    return DEFAULT_TIMEOUT_S


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Run performance benchmarks for metamath and compare against clones.",
    )
    parser.add_argument(
        "binary",
        nargs="?",
        help="Path or command for metamath binary (alternative to --bin).",
    )
    parser.add_argument(
        "--bin",
        dest="bins",
        action="append",
        default=[],
        help="Binary specification '[LABEL=]CMD'. Repeat for A/B comparison (first is baseline).",
    )
    parser.add_argument(
        "--suite",
        choices=SUITE_ORDER,
        default="standard",
        help="Benchmark suite to run (default: standard; 'long' is standalone).",
    )
    parser.add_argument(
        "--category",
        default="",
        help="Comma-separated list of categories to run.",
    )
    parser.add_argument(
        "--filter",
        dest="filter_regex",
        default="",
        help="Regex matching benchmark names to run.",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=None,
        help="Measured iterations per benchmark (default: 3; 1 for --suite long).",
    )
    parser.add_argument(
        "--warmup",
        type=int,
        default=None,
        help="Warmup iterations per benchmark (default: 1; 0 for --suite long).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=None,
        help="Per-invocation timeout in seconds (default: 120, or benchmark-specific timeout such as 3600 for --suite long).",
    )
    parser.add_argument(
        "--db-dir",
        type=Path,
        default=None,
        help="Directory containing real .mm databases (set.mm, iset.mm, nf.mm, ql.mm).",
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=DEFAULT_CACHE_DIR,
        help="Cache directory for generated synthetic databases.",
    )
    parser.add_argument(
        "--relaxed",
        action="store_true",
        help="Skip exact stdout substring checks (useful for clones with different wording).",
    )
    parser.add_argument(
        "--no-check",
        action="store_true",
        help="Record timings even if validation fails (still reports non-zero exit code).",
    )
    parser.add_argument(
        "--no-interleave",
        action="store_true",
        help="Disable alternating-order interleaving across binaries during A/B runs.",
    )
    parser.add_argument(
        "--save",
        type=Path,
        default=None,
        help="Write full benchmark report JSON to this path.",
    )
    parser.add_argument(
        "--csv",
        type=Path,
        default=None,
        help="Export summary table as CSV to this path.",
    )
    parser.add_argument(
        "--diff",
        nargs=2,
        metavar=("BASE_JSON", "CAND_JSON"),
        default=None,
        help="Compare two previously saved JSON reports offline (supports PATH:LABEL).",
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="List available benchmarks and database availability, then exit.",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.diff:
        base_label, base_target = load_target_from_report(args.diff[0])
        cand_label, cand_target = load_target_from_report(args.diff[1])
        ordered = [b.name for b in BENCHMARKS]
        for k in base_target["results"]:
            if k not in ordered:
                ordered.append(k)
        print(
            format_comparison_table(
                base_label,
                base_target["results"],
                cand_label,
                cand_target["results"],
                ordered,
            )
        )
        return 0

    cats = [c for c in args.category.split(",") if c.strip()] if args.category else None
    try:
        selected = select_benchmarks(args.suite, cats, args.filter_regex or None)
    except (ValueError, re.error) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.list:
        synth_cache = args.cache_dir
        print(f"{'Benchmark':24s} {'Cat':8s} {'Suites':28s} {'DB':20s} {'Avail'}")
        print("-" * 92)
        for b in selected:
            if b.db in synthetic.SYNTH_SPECS:
                avail = "generated"
            else:
                found = resolve_db_path(b.db, args.db_dir, {})
                avail = "OK" if found else "missing"
            print(
                f"{b.name:24s} {b.category:8s} {','.join(b.suites):28s} "
                f"{b.db:20s} {avail}"
            )
        _ = synth_cache
        return 0

    runs, warmup = resolve_run_settings(args.suite, args.runs, args.warmup)
    if runs < 1:
        print("error: --runs must be >= 1", file=sys.stderr)
        return 2
    if warmup < 0:
        print("error: --warmup must be >= 0", file=sys.stderr)
        return 2
    if args.timeout is not None and args.timeout <= 0:
        print("error: --timeout must be > 0", file=sys.stderr)
        return 2

    raw_bins: List[str] = list(args.bins)
    if args.binary:
        raw_bins.insert(0, args.binary)
    if not raw_bins:
        default_bin = REPO_ROOT / "metamath"
        if default_bin.is_file() and os.access(default_bin, os.X_OK):
            raw_bins.append(str(default_bin))
        else:
            parser.error("no binary specified and ./metamath not found")

    binaries: List[BinarySpec] = []
    seen_labels: Dict[str, int] = {}
    for raw in raw_bins:
        try:
            spec = parse_binary_spec(raw)
        except (ValueError, FileNotFoundError) as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        if spec.label in seen_labels:
            seen_labels[spec.label] += 1
            spec.label = f"{spec.label}_{seen_labels[spec.label]}"
        else:
            seen_labels[spec.label] = 1
        spec.version = detect_version(spec)
        binaries.append(spec)

    need_synth = any(b.db in synthetic.SYNTH_SPECS for b in selected)
    synth_paths = synthetic.ensure_synthetic_dbs(args.cache_dir) if need_synth else {}

    runnable: List[Tuple[BenchmarkSpec, Path]] = []
    skipped: List[Tuple[BenchmarkSpec, str]] = []
    for b in selected:
        db_path = resolve_db_path(b.db, args.db_dir, synth_paths)
        if db_path is None:
            skipped.append((b, f"{b.db} not found"))
        else:
            runnable.append((b, db_path))

    if skipped:
        print(
            "Skipping unavailable benchmarks: "
            + ", ".join(f"{b.name} ({reason})" for b, reason in skipped),
            file=sys.stderr,
        )
    if not runnable:
        print("error: no runnable benchmarks selected", file=sys.stderr)
        return 2

    all_samples: Dict[str, Dict[str, List[RunSample]]] = {
        bin_spec.label: {b.name: [] for b, _ in runnable} for bin_spec in binaries
    }

    print(
        f"Running {len(runnable)} benchmark(s) "
        f"[suite={args.suite}, runs={runs}, warmup={warmup}, "
        f"binaries={', '.join(b.label for b in binaries)}]"
    )

    for b, db_path in runnable:
        print(f"\n[{b.name}] ({b.category}, {db_path.name})")
        timeout_s = resolve_timeout(b, args.timeout)
        for bin_spec in binaries:
            for w in range(warmup):
                _ = run_single_invocation(
                    bin_spec,
                    b,
                    db_path,
                    timeout=timeout_s,
                    relaxed=args.relaxed,
                    no_check=args.no_check,
                )

        if len(binaries) >= 2 and not args.no_interleave:
            for it in range(runs):
                order = binaries if it % 2 == 0 else list(reversed(binaries))
                for bin_spec in order:
                    s = run_single_invocation(
                        bin_spec,
                        b,
                        db_path,
                        timeout=timeout_s,
                        relaxed=args.relaxed,
                        no_check=args.no_check,
                    )
                    all_samples[bin_spec.label][b.name].append(s)
                    mark = "ok" if s.ok else f"FAIL:{s.reason}"
                    print(
                        f"  run {it + 1}/{runs} {bin_spec.label:16s} "
                        f"wall={s.wall_s:6.3f}s cpu={s.cpu_s:6.3f}s "
                        f"rss={s.max_rss_kib / 1024.0:6.1f}MiB [{mark}]",
                        flush=True,
                    )
        else:
            for bin_spec in binaries:
                for it in range(runs):
                    s = run_single_invocation(
                        bin_spec,
                        b,
                        db_path,
                        timeout=timeout_s,
                        relaxed=args.relaxed,
                        no_check=args.no_check,
                    )
                    all_samples[bin_spec.label][b.name].append(s)
                    mark = "ok" if s.ok else f"FAIL:{s.reason}"
                    print(
                        f"  run {it + 1}/{runs} {bin_spec.label:16s} "
                        f"wall={s.wall_s:6.3f}s cpu={s.cpu_s:6.3f}s "
                        f"rss={s.max_rss_kib / 1024.0:6.1f}MiB [{mark}]",
                        flush=True,
                    )

    targets_out: List[dict] = []
    any_failed = False
    runnable_specs = [b for b, _ in runnable]
    for bin_spec in binaries:
        res_map: Dict[str, dict] = {}
        for b in runnable_specs:
            summary = summarize_samples(b, all_samples[bin_spec.label][b.name])
            if not summary["ok"]:
                any_failed = True
            res_map[b.name] = summary
        targets_out.append(
            {
                "label": bin_spec.label,
                "command": bin_spec.command,
                "version": bin_spec.version,
                "results": res_map,
            }
        )

    report = {
        "schema_version": SCHEMA_VERSION,
        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "machine": collect_machine_info(),
        "git_sha": _git_sha(),
        "config": {
            "suite": args.suite,
            "runs": runs,
            "warmup": warmup,
            "timeout": (
                args.timeout
                if args.timeout is not None
                else (LONG_DEFAULT_TIMEOUT_S if args.suite == "long" else DEFAULT_TIMEOUT_S)
            ),
            "relaxed": args.relaxed,
            "no_check": args.no_check,
            "interleaved": (len(binaries) >= 2 and not args.no_interleave),
        },
        "targets": targets_out,
    }

    print()
    for target in targets_out:
        print(format_single_table(target, runnable_specs))
        print()

    if len(targets_out) >= 2:
        base_t = targets_out[0]
        ordered_names = [b.name for b in runnable_specs]
        for cand_t in targets_out[1:]:
            print(
                format_comparison_table(
                    base_t["label"],
                    base_t["results"],
                    cand_t["label"],
                    cand_t["results"],
                    ordered_names,
                )
            )
            print()

    if args.save:
        args.save.parent.mkdir(parents=True, exist_ok=True)
        args.save.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Saved JSON report to {args.save}")

    if args.csv:
        write_csv_report(args.csv, report)
        print(f"Saved CSV report to {args.csv}")

    return 1 if any_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
