#!/usr/bin/env python3
"""Unit and smoke tests for the perf/ benchmark suite."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PERF_DIR = Path(__file__).resolve().parent
REPO_ROOT = PERF_DIR.parent
METAMATH_BIN = REPO_ROOT / "metamath"

if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import run_perf  # noqa: E402
import synthetic  # noqa: E402


class SyntheticTests(unittest.TestCase):
    def test_compressed_index_encoding(self) -> None:
        self.assertEqual(synthetic.encode_compressed_index(1), "A")
        self.assertEqual(synthetic.encode_compressed_index(20), "T")
        self.assertEqual(synthetic.encode_compressed_index(21), "UA")
        self.assertEqual(synthetic.encode_compressed_index(40), "UT")
        self.assertEqual(synthetic.encode_compressed_index(41), "VA")
        self.assertEqual(synthetic.encode_compressed_index(120), "YT")
        self.assertEqual(synthetic.encode_compressed_index(121), "UUA")

    def test_generation_is_deterministic(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "a.mm"
            p2 = Path(tmp) / "b.mm"
            synthetic.generate_synthetic_db(p1, num_theorems=40, include_compressed=True, seed=7)
            synthetic.generate_synthetic_db(p2, num_theorems=40, include_compressed=True, seed=7)
            self.assertEqual(p1.read_text(encoding="ascii"), p2.read_text(encoding="ascii"))

    @unittest.skipUnless(METAMATH_BIN.is_file(), "requires built ./metamath binary")
    def test_generated_dbs_verify_in_metamath(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            paths = synthetic.ensure_synthetic_dbs(tmp)
            for name, db_path in paths.items():
                proc = subprocess.run(
                    [str(METAMATH_BIN), db_path.name],
                    input="set scroll continuous\nverify proof *\nexit\n",
                    text=True,
                    capture_output=True,
                    cwd=tmp,
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 0, msg=f"{name}: {proc.stdout}\n{proc.stderr}")
                self.assertIn("All proofs in the database were verified", proc.stdout, msg=name)
                self.assertNotIn("?Error", proc.stdout, msg=name)
                self.assertNotIn("?BUG CHECK", proc.stdout, msg=name)
                self.assertNotIn("?Warning", proc.stdout, msg=name)


class RunPerfUnitTests(unittest.TestCase):
    def test_long_suite_is_standalone_and_has_areacirc(self) -> None:
        self.assertIn("pa_minimize_areacirc", run_perf.BENCHMARK_BY_NAME)
        self.assertIn("minimize_all_set_full", run_perf.BENCHMARK_BY_NAME)
        long_specs = run_perf.select_benchmarks("long")
        self.assertEqual(
            [s.name for s in long_specs],
            ["pa_minimize_areacirc", "minimize_all_set_full"],
        )
        full_names = {s.name for s in run_perf.select_benchmarks("full")}
        self.assertNotIn("pa_minimize_areacirc", full_names)
        self.assertNotIn("minimize_all_set_full", full_names)
        for name in ("pa_minimize_areacirc", "minimize_all_set_full"):
            spec = run_perf.BENCHMARK_BY_NAME[name]
            self.assertEqual(spec.timeout_s, run_perf.LONG_DEFAULT_TIMEOUT_S)
            self.assertEqual(spec.expect_files, ("out.mm",))

    def test_resolve_run_settings_and_timeout(self) -> None:
        self.assertEqual(run_perf.resolve_run_settings("standard", None, None), (3, 1))
        self.assertEqual(run_perf.resolve_run_settings("long", None, None), (1, 0))
        self.assertEqual(run_perf.resolve_run_settings("long", 2, 1), (2, 1))
        self.assertEqual(run_perf.resolve_run_settings("standard", 5, 0), (5, 0))

        default_spec = run_perf.BENCHMARK_BY_NAME["parse_synth"]
        long_spec = run_perf.BENCHMARK_BY_NAME["pa_minimize_areacirc"]
        self.assertEqual(run_perf.resolve_timeout(default_spec, None), run_perf.DEFAULT_TIMEOUT_S)
        self.assertEqual(run_perf.resolve_timeout(long_spec, None), run_perf.LONG_DEFAULT_TIMEOUT_S)
        self.assertEqual(run_perf.resolve_timeout(long_spec, 42.0), 42.0)

    def test_parse_binary_spec_with_label(self) -> None:
        spec = run_perf.parse_binary_spec(f"ref={sys.executable} -S")
        self.assertEqual(spec.label, "ref")
        self.assertEqual(spec.argv[0], sys.executable)
        self.assertEqual(spec.argv[1], "-S")

    def test_parse_binary_spec_missing_raises(self) -> None:
        with self.assertRaises(FileNotFoundError):
            run_perf.parse_binary_spec("missing=/nonexistent/metamath-bin")

    def test_geometric_mean(self) -> None:
        gm = run_perf.geometric_mean([1.0, 4.0])
        self.assertIsNotNone(gm)
        self.assertAlmostEqual(gm, 2.0, places=6)
        self.assertIsNone(run_perf.geometric_mean([]))

    def test_validate_run_modes(self) -> None:
        spec = run_perf.BenchmarkSpec(
            name="t",
            category="verify",
            suites=("core",),
            db="synth_large.mm",
            commands="verify proof *\n",
            description="test",
            expect_substrings=("All proofs verified",),
            expect_files=("out.mm",),
        )
        with tempfile.TemporaryDirectory() as tmp:
            run_dir = Path(tmp)
            (run_dir / "out.mm").write_text("ok", encoding="utf-8")

            ok, _ = run_perf.validate_run(spec, 0, "All proofs verified", "", run_dir)
            self.assertTrue(ok)

            # Warnings must not fail validation (e.g. missing GIF icons in html_set).
            ok, _ = run_perf.validate_run(
                spec, 0, "?Warning: missing gif\nAll proofs verified", "", run_dir
            )
            self.assertTrue(ok)

            ok, reason = run_perf.validate_run(spec, 0, "?Error: boom\nAll proofs verified", "", run_dir)
            self.assertFalse(ok)
            self.assertIn("?Error", reason)

            ok, reason = run_perf.validate_run(spec, 0, "?BUG CHECK\nAll proofs verified", "", run_dir)
            self.assertFalse(ok)
            self.assertIn("?BUG CHECK", reason)

            # Missing expected substring fails strictly, passes with relaxed=True.
            ok, _ = run_perf.validate_run(spec, 0, "custom wording", "", run_dir, relaxed=False)
            self.assertFalse(ok)
            ok, _ = run_perf.validate_run(spec, 0, "custom wording", "", run_dir, relaxed=True)
            self.assertTrue(ok)

            # Missing expected file fails even in relaxed mode.
            (run_dir / "out.mm").unlink()
            ok, reason = run_perf.validate_run(spec, 0, "custom wording", "", run_dir, relaxed=True)
            self.assertFalse(ok)
            self.assertIn("out.mm", reason)

    @unittest.skipUnless(METAMATH_BIN.is_file(), "requires built ./metamath binary")
    def test_end_to_end_core_ab_save_and_diff(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cache_dir = Path(tmp) / "cache"
            report_path = Path(tmp) / "ab.json"
            csv_path = Path(tmp) / "ab.csv"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(PERF_DIR / "run_perf.py"),
                    "--suite", "core",
                    "--runs", "1",
                    "--warmup", "0",
                    "--cache-dir", str(cache_dir),
                    "--bin", f"base={METAMATH_BIN}",
                    "--bin", f"cand={METAMATH_BIN}",
                    "--save", str(report_path),
                    "--csv", str(csv_path),
                ],
                text=True,
                capture_output=True,
                timeout=60,
            )
            self.assertEqual(proc.returncode, 0, msg=f"{proc.stdout}\n{proc.stderr}")
            self.assertIn("Overall geometric mean (5 passed benchmark(s))", proc.stdout)
            data = json.loads(report_path.read_text(encoding="utf-8"))
            self.assertEqual(len(data["targets"]), 2)
            self.assertEqual(len(data["targets"][0]["results"]), 5)
            self.assertTrue(csv_path.is_file())

            diff_proc = subprocess.run(
                [
                    sys.executable,
                    str(PERF_DIR / "run_perf.py"),
                    "--diff",
                    f"{report_path}:base",
                    f"{report_path}:cand",
                ],
                text=True,
                capture_output=True,
                timeout=15,
            )
            self.assertEqual(diff_proc.returncode, 0, msg=f"{diff_proc.stdout}\n{diff_proc.stderr}")
            self.assertIn("Overall geometric mean (5 passed benchmark(s))", diff_proc.stdout)


if __name__ == "__main__":
    unittest.main()
