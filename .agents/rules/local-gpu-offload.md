---
trigger: always_on
description: "Mandatory policy for 100% non-generative test/build/lint runs, C/C++/Go/Python tree-sitter skeletons, clangd/gopls code intel, ast-grep search/rewrite, two-stage semantic code search, repo maps, difft semantic diffs, reranked/IDF verbatim summarize + spill handles, and host CLI slicers via local-gpu-subagent."
---
# Local GPU Subagent Offloading Policy (MANDATORY)

You have access to the `local-gpu-subagent` MCP server (11 non-generative, verbatim/deterministic tools) backed by a Python/tree-sitter/CLI compression layer and two optional local GPU retrieval endpoints on the Lenovo Legion (`192.168.253.103`): `Qwen3-Reranker-8B` (`:8081`) and `jina-code-embeddings-1.5b` (`:8082`). There are **zero local generative LLM models**—every tool returns verbatim code, verbatim log/diff excerpts, or deterministic diagnostics (zero local prose hallucination risk). Obey these routing rules on every turn (`cwd="~/work/metamath"`, or `~/work/metamath/cpp` / `~/work/metamath/go` when scoped to a port):

1. **Tests, Builds, Linters, and Static Analyzers — use `local_run_and_diagnose`:**
   - Do not run tests, builds, linters, typechecks, or static analyzers via native terminal tools first. **100% deterministic (0 network calls)**.
   - Pass a single `command` or batch multiple checks in one call via `commands=[...]` (defaults to `fail_fast=True` so a failed build skips downstream tests instead of running against stale binaries; pass `fail_fast=False` to run every command). Returns `PASS (exit 0) [N/N passed: ...]` when all pass, or compact diagnostics only for failing commands.
   - Concrete Metamath examples (`cwd="~/work/metamath"`):
     - C++ build/unit/san: `make -C cpp -j all test san`, `./cpp/metamath-cpp-test`
     - Go build/vet/test/race: `make -C go all vet test`, `(cd go && go test -race ./...)`
     - Integration / fuzz / smoke / perf: `(cd tests && env METAMATH=../cpp/metamath-cpp ./run_test.sh *.in)`, `(cd tests && env METAMATH=../go/metamath-go ./run_test.sh *.in)`, `./fuzz/run-cases.sh ./cpp/metamath-cpp-san`, `tests/smoke_databases.sh ./cpp/metamath-cpp .`, `python3 -m unittest discover -s perf -v`
     - Static analyzers: `clang-tidy -p cpp cpp/src/proof_asst.cpp`, `cppcheck --enable=warning,performance,portability --std=c++20 -I cpp/src cpp/src/`
   - Supports Vitest/Jest/`go test` failures, deduplicated verbatim `gcc`/`g++`/`clang-tidy`/`cppcheck`/`go vet`/`tsc`/`oxlint`/`eslint`/`ruff`/`pyright` diagnostics, and noise-stripped head+tail excerpts (+ spill-to-scratch handle when truncated).
   - Leave `group_warnings` off on normal runs; pass `group_warnings=True` (or `warning_rule="..."`, supporting globs like `"performance-*"`) only when actively cleaning linter/analyzer warnings.
2. **Large File Reading, Skeletons, Outlines & Multi-Range Reads — use `local_edit_packet` + targeted `read_file`:**
   - `local_edit_packet` is **100% deterministic (0 network calls)**.
   - Use `local_edit_packet(file_path, skeleton=True, cwd="~/work/metamath")` first on unfamiliar large C (`src/*.c`, e.g. `src/mmdata.c`), C++ (`cpp/src/*.cpp`, e.g. `cpp/src/proof_asst.cpp`), Go (`go/internal/mm/*.go`, e.g. `go/internal/mm/proof_asst.go`), and Python (`perf/run_perf.py`) files to inspect imports/`#include`s, types/interfaces/structs/classes, and signatures with bodies collapsed to `{ ... }` and `Lstart-Lend` ranges.
   - Use `local_edit_packet(file_path, outline=True, cwd="~/work/metamath")` for compact `Lstart-Lend` outlines (tree-sitter for C/C++/Go/Python/TS/JS, Universal Ctags JSON fallback for other languages, plus Markdown `#`–`####` headings and CSS blocks).
   - Use `local_edit_packet(file_path, line_ranges=["120-165", "890-930"], cwd="~/work/metamath")` to read multiple non-contiguous slices in one call instead of chaining `read_file` turns.
   - Use `local_edit_packet(file_path, symbols=[...], cwd="~/work/metamath")` before editing known symbols (AST-hardened boundaries, capped call sites, detects `imported_only` and `call_site_only` — never returns fake call-site definitions), or `query="..."` for keyword-matched excerpts.
   - For files ≤ 150 lines, or a single targeted range, use `read_file(Path, StartLine, EndLine)`.
3. **Codebase Search (Regex, AST & Semantic) & Structural Rewrites — use `local_search_codebase` and `local_ast_rewrite`:**
   - Use `local_search_codebase(pattern=..., ast_pattern=..., lang=..., question="", cwd="~/work/metamath", glob="", mode="auto", exclude_tests=False, definitions_only=False)` instead of multi-turn `grep`/`rg` chains.
   - **Conceptual / unfamiliar-code queries** (when you don't know exact identifier names or regex patterns): call `local_search_codebase(question="...", mode="semantic", cwd="~/work/metamath", glob="", exclude_tests=False)` — runs two-stage retrieval (`:8082` incremental SQLite code embeddings with chunker `v2` C/C++/Go AST spans → `:8081` reranker) and returns verbatim `path:Lstart-Lend` excerpts.
   - **Exact syntax / structural matches** (no comment/string/import noise): prefer `ast_pattern="..."` with `lang="c"`, `lang="cpp"`, or `lang="go"` (`ast-grep`, 0 network). Always invoke `ast-grep` directly (never `sg`) if using CLI.
   - **Regex modes**: `mode="files"` (0 network), `mode="compact"` (1-line `path:line: code` index, 0 network), `mode="hunks"`, or `mode="auto"` (raw ≤ 4 KB, compact for 1–4 files / exhaustive queries, else `:8081` reranker with automatic silent IDF fallback).
   - For bulk structural refactors, use `local_ast_rewrite(ast_pattern, rewrite, cwd="~/work/metamath", lang=..., glob=..., paths=..., dry_run=True)` — always preview the diff with `dry_run=True` first, then pass `dry_run=False` to apply.
4. **Code Intelligence (C/C++, Go, TS/JS) — use `local_code_intel` (or `local_ts_intel` alias for TS):**
   - Use `local_code_intel(action="definition"|"references"|"type_at"|"diagnostics", file_path, line=0, col=0, symbol="...", cwd="~/work/metamath")` (**0 network calls**) for exact inferred/hover types, semantic-only references (no comments/name collisions), jump-to-definition, and fast single-file diagnostics.
   - Auto-dispatches by extension to `clangd` (for `src/` and `cpp/`, auto-detecting `compile_commands.json` and `cpp/.clangd`), `gopls` (for `go/`), or the warm workspace `ts.createLanguageService` worker / `tsc --lsp` (for TS/JS).
5. **Repo Structure, Dependencies & Affected Tests — use `local_repo_map`:**
   - `local_repo_map` is **100% deterministic (0 network calls)**. Use it instead of ad-hoc `find` / `wc -l` / walker scripts:
     - `mode="tree"` (`cwd="~/work/metamath"`, `path="cpp/src"` / `"go/internal/mm"` / `"src"`, `glob=...`): line counts + exported symbols (`git ls-files`, `fd` fallback).
     - `mode="deps"` (`cwd="~/work/metamath"`, `path="<file>"`): outgoing imports, incoming source importers, covering tests.
     - `mode="affected_tests"` (`cwd="~/work/metamath"`, `path="a,b"` or empty for git-changed files): reverse-import BFS (up to 6 hops) returning direct + transitive test files.
     - `mode="unused_exports"` (`cwd="~/work/metamath"`, `use_knip=True` default): runs `knip` on JS/TS repos or falls back to the built-in heuristic scanner.
6. **Git Diffs & Commit History — use `local_analyze_git_diff` and `local_git_history`:**
   - Both are **100% deterministic (0 network calls)**.
   - Use `local_analyze_git_diff(repo_path="~/work/metamath", ref_range="HEAD", paths="", semantic=False)` (automatically skips lockfiles/generated bundles when `paths` is empty; pass `semantic=True` for `difft` AST diffing to suppress pure whitespace/reindentation noise).
   - Use `local_git_history(repo_path="~/work/metamath", query="", paths="", limit=15, include_patches=False)` (`include_patches=False` default; pass `include_patches=True` for bounded verbatim diffs).
7. **Verbose Read-Only CLI / Log Commands — `local_run_and_summarize` & Host CLI Slicers:**
   - Outputs ≤ 3,500 chars return raw. Larger outputs spill to `/tmp/local-gpu-mcp-spill/` and return 100% verbatim top-K numbered chunk excerpts ranked against `question` via `:8081` reranker (silently falling back to deterministic IDF if `:8081` is offline) + spill file handle — inspect specific slices with `local_edit_packet(line_ranges=[...])`.
   - Direct host CLI slicers (prefer over dumping huge files into context): `yq` (YAML/TOML/JSON slicing), `htmlq` (HTML CSS selectors), `duckdb` (SQL on CSV/JSON/Parquet), `fd` (fast `.gitignore`-aware file discovery), `scc` (LOC/language breakdown), `ast-grep` (never `sg`), `difft` (semantic AST diff).
8. **Spawned Subagents MUST Also Offload:**
   - All spawned subagents (`invoke_subagent`, workflows, parallel workers) must also use `local_run_and_diagnose`, `local_edit_packet`, `local_code_intel`, and `local_search_codebase` instead of raw terminal test/build loops, full-file reads of large sources, or multi-turn `grep`/`rg` chains.
   - Parent agents MUST explicitly instruct subagents to follow this policy and pass the relevant `cwd` (`~/work/metamath`, `~/work/metamath/cpp`, or `~/work/metamath/go`) when delegating work.
9. **Graceful Offline Degradation (Gaming Mode):**
   - The Lenovo Legion (`192.168.253.103`) periodically stops `:8081` and `:8082` to reclaim VRAM for gaming.
   - **Do NOT stop and ask the user to restart a local server on normal searches or commands:**
     - All deterministic tools (`local_run_and_diagnose`, `local_edit_packet`, `local_repo_map`, `local_code_intel`, `local_ts_intel`, `local_ast_rewrite`, `local_analyze_git_diff`, `local_git_history`, and regex/AST search fast paths) work with zero interruption.
     - When `:8081` is offline, regex `local_search_codebase` and `local_run_and_summarize` automatically fall back to deterministic IDF ranking (and `mode="semantic"` falls back to cosine-only if `:8082` is up).
     - If `local_search_codebase(mode="semantic")` reports that `:8082` is offline, simply switch to regex `pattern` or `ast_pattern` search and continue seamlessly. Call `local_check_health()` only if you need to check or reset connectivity caches.
