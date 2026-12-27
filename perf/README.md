# Metamath Performance Benchmark Suite

Zero-dependency Python 3 harness for benchmarking `metamath` and comparing it
head-to-head against a clone implementation across parsing, verification,
markup checking, queries, compression, writing/extraction, Proof Assistant
operations, and HTML generation.

## Quick start

Run the self-contained `core` suite (generates cached synthetic `.mm` databases
under `perf/.cache/` on first run; no external databases required):

```sh
./perf/run_perf.py --suite core ./metamath
```

Run the default `standard` suite (uses local `set.mm`, `iset.mm`, `nf.mm`, and
`ql.mm` when present in the repo root or `--db-dir`):

```sh
./perf/run_perf.py ./metamath
```

Save a reference baseline JSON and diff a clone against it later:

```sh
./perf/run_perf.py --suite standard ./metamath --save perf/results/c-baseline.json
./perf/run_perf.py --suite standard --relaxed /path/to/clone --save perf/results/clone.json
./perf/run_perf.py --diff perf/results/c-baseline.json perf/results/clone.json
```

Run a live interleaved A/B comparison (alternates execution order on each
iteration to cancel thermal/load drift):

```sh
./perf/run_perf.py --suite quick --bin c-ref=./metamath --bin clone=/path/to/clone
```

List all benchmarks and check database availability:

```sh
./perf/run_perf.py --list
```

## Incremental clone workflow

When implementing a clone one subsystem at a time, filter by category or name
and use `--relaxed` if output wording differs from `metamath`:

```sh
./perf/run_perf.py --suite core --category parse,verify --relaxed \
  --bin c-ref=./metamath --bin clone=/path/to/clone
```

You can also pass flags or a wrapper command inside `--bin`:

```sh
./perf/run_perf.py --suite quick --bin "clone=my-clone --threads 4" --bin c-ref=./metamath
```

Export summary metrics as CSV with `--csv perf/results/out.csv`, or compare
named targets inside multi-binary JSON reports with `--diff report.json:base report.json:cand`.

## Suites

Suites `core`, `quick`, `standard`, and `full` are cumulative; `long` is a
standalone multi-minute stress suite:

| Suite | Count | Databases | Typical purpose |
| --- | ---: | --- | --- |
| `core` | 5 | synthetic `.mm` + `tests/big-unifier.mm` | Fast CI/offline check; zero external DBs |
| `quick` | 15 | `core` + `ql.mm`, `nf.mm`, `iset.mm` | Fast real-world iteration loop |
| `standard` | 23 | `quick` + `set.mm` | Default full comparison baseline |
| `full` | 27 | `standard` + heavy stress cases | Deep profiling (`write /rewrap`, `show usage *`, `compress nf.mm`, `sqrt2irr`) |
| `long` | 1 | `set.mm` (standalone) | Multi-minute stress test (`pa_minimize_areacirc`: `minimize */allow */no_new ax-*`, `save new /compressed`, `write source out.mm /rewrap`); defaults to `--runs 1 --warmup 0` and a `3600`s timeout |

Unavailable real databases are skipped with a stderr note. Pass `--db-dir PATH`
if your `.mm` files live outside the repository root.

## Categories

| Category | Exercises |
| --- | --- |
| `parse` | Database reading, lexing, scoping, and AST/statement ingestion |
| `verify` | Full RPN / compressed proof verification and `$d` checks |
| `markup` | `verify markup *` comment, heading, bibliography, and mathbox checks |
| `query` | `search`, `show trace_back`, and `show usage` |
| `compress` | `save proof * /compressed` |
| `write` | `write source`, `/rewrap`, and `/extract` |
| `pa` | Proof Assistant `unify all` and `minimize_with *` |
| `html` | `show statement .../html` rendering |

## Metrics

Each invocation runs in an isolated temporary directory with the `.mm` file
symlinked under its basename (so Metamath does not treat `/` as a qualifier).

- **Wall (s)**: elapsed real time (`time.perf_counter()`). Best end-to-end latency metric.
- **CPU (s)**: `ru_utime + ru_stime` collected via `os.wait4()`. Useful when comparing single-threaded C vs a multithreaded clone (if `CPU > Wall`, multiple cores were used).
- **RSS (MiB)**: median peak resident set size (`ru_maxrss`).
- **Speedup**: `baseline_wall / candidate_wall` (`> 1.00x` means the candidate is faster).
- **RSS x**: `candidate_rss / baseline_rss` (`< 1.00x` means the candidate uses less memory).
- **Geometric mean**: reported per category and overall across benchmarks that passed validation for both targets.

Validation fails on non-zero exit codes, `?BUG CHECK`, `?Error`, missing/empty
expected output files, or (unless `--relaxed` is set) missing expected stdout
markers. Warnings such as `?Warning` about missing `.gif` icons during HTML
rendering are allowed.

## Testing the suite itself

```sh
python3 -m unittest discover -s perf -v
```

## Adding benchmarks

Append a `BenchmarkSpec` entry to `BENCHMARKS` in `perf/run_perf.py`, specifying
`name`, `category`, `suites`, `db`, `commands`, `description`, and optional
`expect_substrings` / `expect_files`.
