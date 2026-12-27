# AGENTS.md

## Building & Testing

When autotools (`autoreconf`, `autoconf`, `automake`) are installed, use `./build.sh` (and `./build.sh -qt` for unit tests). Note that `build.sh` does not enable `set -e` and can exit `0` without producing binaries if autotools are missing. When autotools are unavailable, compile directly with `gcc` (sources do not include `config.h`, and flags match `README.TXT` / `configure.ac`):

```sh
# Release executable
gcc src/*.c -o metamath -O3 -funroll-loops -finline-functions -fomit-frame-pointer -DINLINE=inline

# Unit-test executable
gcc src/*.c -o metamath_test -DTEST_ENABLE -O3 -funroll-loops -finline-functions -fomit-frame-pointer -DINLINE=inline

# Sanitizer executable (ASan + UBSan)
./fuzz/build-sanitizer.sh
```

Run existing test suites:

```sh
# Integration tests (42 .in files)
(cd tests && env METAMATH=../metamath ./run_test.sh *.in)

# C unit/regression tests
./metamath_test

# Sanitizer regression cases (29 .cmd files; open-* cases are expected failures)
./fuzz/run-cases.sh

# Real database smoke test (requires local set.mm and iset.mm)
tests/smoke_databases.sh ./metamath .
```

## Performance Tests & Comparisons (`perf/`)

The `perf/` directory contains a zero-dependency Python 3 benchmark suite for measuring `metamath` and comparing it head-to-head against a clone implementation.

### Key files
- `perf/run_perf.py` — main runner, interleaved A/B comparator, JSON/CSV reporter, and offline `--diff` tool.
- `perf/synthetic.py` — deterministic generator for cached valid propositional calculus databases (`synth_medium.mm`, `synth_large.mm`) stored under `perf/.cache/`.
- `perf/test_perf.py` — unit and smoke tests for the harness itself.
- `perf/README.md` — full user documentation.

Generated artifacts (`perf/.cache/`, `perf/results/`, `*.json`, `*.csv`, `__pycache__/`) are ignored via `perf/.gitignore`.

### Suites & categories

Suites `core`, `quick`, `standard`, and `full` are cumulative; `long` is a standalone multi-minute stress suite:

| Suite | Benchmarks | Databases | Purpose |
| --- | ---: | --- | --- |
| `core` | 5 | synthetic `.mm` + `tests/big-unifier.mm` | Fast self-contained check; no external DBs needed |
| `quick` | 15 | `core` + `ql.mm`, `nf.mm`, `iset.mm` | Fast real-database iteration loop |
| `standard` | 23 | `quick` + `set.mm` | Default comparison baseline |
| `full` | 27 | `standard` + heavy stress cases | Deep profiling (`write /rewrap`, `show usage *`, `compress nf.mm`, `sqrt2irr`) |
| `long` | 1 | `set.mm` (standalone) | Multi-minute stress test (`pa_minimize_areacirc`: `minimize */allow */no_new ax-*`, `save new /compressed`, `write source out.mm /rewrap`); defaults to `--runs 1 --warmup 0` and a `3600`s timeout |

Categories: `parse`, `verify`, `markup`, `query`, `compress`, `write`, `pa`, `html`.

Database discovery checks `--db-dir` (if given), the repo root, and `<repo>/set.mm`. Missing real databases are skipped with a stderr note.

### Common commands

List benchmarks and check database availability:

```sh
./perf/run_perf.py --list
```

Run a single-binary baseline and save JSON / CSV reports:

```sh
./perf/run_perf.py --suite core ./metamath
./perf/run_perf.py --suite standard ./metamath --save perf/results/c-baseline.json --csv perf/results/c-baseline.csv
```

Run a live interleaved A/B comparison (alternates execution order on each iteration to cancel thermal/load drift; first binary is baseline):

```sh
./perf/run_perf.py --suite quick --bin c-ref=./metamath --bin clone=/path/to/clone
```

Save a clone run and diff offline against a saved baseline (use `PATH:LABEL` to pick a target from a multi-binary JSON report):

```sh
./perf/run_perf.py --suite standard --relaxed /path/to/clone --save perf/results/clone.json
./perf/run_perf.py --diff perf/results/c-baseline.json perf/results/clone.json
./perf/run_perf.py --diff report.json:base report.json:cand
```

### Incremental clone workflow

When implementing or tuning a clone one subsystem at a time:
- Filter with `--category parse,verify` or `--filter REGEX`.
- Pass `--relaxed` if the clone's stdout wording differs from `metamath` (still checks exit code `0`, no `?Error`/`?BUG CHECK`, and expected output files).
- Tune sampling with `--runs N` (default `3`), `--warmup N` (default `1`), and `--timeout SEC` (default `120`).
- Pass commands with arguments inside `--bin`, e.g. `--bin "clone=my-clone --threads 4"`.
- Pass `--no-interleave` to run all iterations of each binary consecutively instead of alternating.
- Use `--no-check` only when diagnosing failing runs (still returns non-zero exit status on failure).

### Metrics & validation

Each invocation runs in an isolated temporary directory with the `.mm` file symlinked under its basename (so Metamath does not interpret `/` as a command qualifier).

- **Wall (s)**: elapsed real time (`time.perf_counter()`).
- **CPU (s)**: `ru_utime + ru_stime` via `os.wait4()` (`CPU > Wall` indicates multithreading).
- **RSS (MiB)**: median peak resident set size (`ru_maxrss`).
- **Speedup**: `baseline_wall / candidate_wall` (`> 1.00x` means candidate is faster).
- **RSS x**: `candidate_rss / baseline_rss` (`< 1.00x` means candidate uses less memory).
- **Geometric mean**: reported per category and overall across benchmarks that passed validation for both targets.

Validation fails on non-zero exit codes, `?BUG CHECK`, `?Error`, missing/empty expected files, or (unless `--relaxed` is set) missing expected stdout substrings. `?Warning` messages (such as missing `.gif` files during HTML rendering) are allowed.

### Testing the performance harness

```sh
python3 -m unittest discover -s perf -v
```
