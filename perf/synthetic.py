#!/usr/bin/env python3
"""Deterministic generator for self-contained Metamath benchmark databases.

Generates valid classical propositional calculus databases (zero external
dependencies) so the ``core`` benchmark suite can run in any checkout without
downloading ``set.mm`` or other real databases.
"""

from __future__ import annotations

import hashlib
import os
import random
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

GENERATOR_VERSION = "1"

VAR_ORDER: Tuple[str, ...] = ("ph", "ps", "ch", "th", "ta", "et")
VAR_HYP: Dict[str, str] = {
    "ph": "wph",
    "ps": "wps",
    "ch": "wch",
    "th": "wth",
    "ta": "wta",
    "et": "wet",
}

# WFF AST:
#   ("var", name)
#   ("not", a)
#   ("imp", a, b)
Wff = Tuple


def wvar(name: str) -> Wff:
    return ("var", name)


def wnot(a: Wff) -> Wff:
    return ("not", a)


def wimp(a: Wff, b: Wff) -> Wff:
    return ("imp", a, b)


def wff_tokens(w: Wff) -> List[str]:
    kind = w[0]
    if kind == "var":
        return [w[1]]
    if kind == "not":
        return ["-.", *wff_tokens(w[1])]
    if kind == "imp":
        return ["(", *wff_tokens(w[1]), "->", *wff_tokens(w[2]), ")"]
    raise ValueError(f"unknown wff node: {w!r}")


def wff_rpn(w: Wff) -> List[str]:
    kind = w[0]
    if kind == "var":
        return [VAR_HYP[w[1]]]
    if kind == "not":
        return [*wff_rpn(w[1]), "wn"]
    if kind == "imp":
        return [*wff_rpn(w[1]), *wff_rpn(w[2]), "wi"]
    raise ValueError(f"unknown wff node: {w!r}")


def wff_vars(w: Wff) -> Set[str]:
    kind = w[0]
    if kind == "var":
        return {w[1]}
    if kind == "not":
        return wff_vars(w[1])
    if kind == "imp":
        return wff_vars(w[1]) | wff_vars(w[2])
    raise ValueError(f"unknown wff node: {w!r}")


# Proof object: (proven_wff, rpn_labels)
Proof = Tuple[Wff, List[str]]


def mk_ax1(a: Wff, b: Wff) -> Proof:
    return (wimp(a, wimp(b, a)), [*wff_rpn(a), *wff_rpn(b), "ax-1"])


def mk_ax2(a: Wff, b: Wff, c: Wff) -> Proof:
    stmt = wimp(
        wimp(a, wimp(b, c)),
        wimp(wimp(a, b), wimp(a, c)),
    )
    return (stmt, [*wff_rpn(a), *wff_rpn(b), *wff_rpn(c), "ax-2"])


def mk_ax3(a: Wff, b: Wff) -> Proof:
    stmt = wimp(wimp(wnot(a), wnot(b)), wimp(b, a))
    return (stmt, [*wff_rpn(a), *wff_rpn(b), "ax-3"])


def mk_mp(pf_a: Proof, pf_ab: Proof) -> Proof:
    a, rpn_a = pf_a
    ab, rpn_ab = pf_ab
    if ab[0] != "imp" or ab[1] != a:
        raise ValueError(f"invalid ax-mp application: {a!r} vs {ab!r}")
    b = ab[2]
    return (b, [*wff_rpn(a), *wff_rpn(b), *rpn_a, *rpn_ab, "ax-mp"])


def mk_id(a: Wff) -> Proof:
    return (wimp(a, a), [*wff_rpn(a), "id"])


def mk_a1i(b: Wff, pf_a: Proof) -> Proof:
    a, rpn_a = pf_a
    return (wimp(b, a), [*wff_rpn(a), *wff_rpn(b), *rpn_a, "a1i"])


def mk_a2i(pf_abc: Proof) -> Proof:
    abc, rpn_abc = pf_abc
    if abc[0] != "imp" or abc[2][0] != "imp":
        raise ValueError(f"invalid a2i application: {abc!r}")
    a, b, c = abc[1], abc[2][1], abc[2][2]
    return (
        wimp(wimp(a, b), wimp(a, c)),
        [*wff_rpn(a), *wff_rpn(b), *wff_rpn(c), *rpn_abc, "a2i"],
    )


def mk_mpd(pf_ab: Proof, pf_abc: Proof) -> Proof:
    ab, rpn_ab = pf_ab
    abc, rpn_abc = pf_abc
    if ab[0] != "imp" or abc[0] != "imp" or abc[2][0] != "imp":
        raise ValueError("invalid mpd application: shape mismatch")
    a, b = ab[1], ab[2]
    if abc[1] != a or abc[2][1] != b:
        raise ValueError("invalid mpd application: antecedent mismatch")
    c = abc[2][2]
    return (
        wimp(a, c),
        [*wff_rpn(a), *wff_rpn(b), *wff_rpn(c), *rpn_ab, *rpn_abc, "mpd"],
    )


def mk_syl(pf_ab: Proof, pf_bc: Proof) -> Proof:
    ab, rpn_ab = pf_ab
    bc, rpn_bc = pf_bc
    if ab[0] != "imp" or bc[0] != "imp" or ab[2] != bc[1]:
        raise ValueError("invalid syl application")
    a, b, c = ab[1], ab[2], bc[2]
    return (
        wimp(a, c),
        [*wff_rpn(a), *wff_rpn(b), *wff_rpn(c), *rpn_ab, *rpn_bc, "syl"],
    )


def encode_compressed_index(idx: int) -> str:
    """Encode a 1-based Metamath compressed proof index (A-T, U-Y prefix)."""
    if idx < 1:
        raise ValueError(f"compressed proof index must be >= 1, got {idx}")
    n = idx - 1
    low = chr(ord("A") + (n % 20))
    q = n // 20
    high: List[str] = []
    while q > 0:
        q -= 1
        high.append(chr(ord("U") + (q % 5)))
        q //= 5
    return "".join(reversed(high)) + low


def compress_proof(
    rpn: Sequence[str],
    mandatory_hyps: Sequence[str],
) -> Tuple[List[str], str]:
    """Encode an uncompressed RPN proof into Metamath compressed format.

    Returns ``(label_table, encoded_letters)``. Mandatory hypotheses occupy
    indices ``1..len(mandatory_hyps)`` and are omitted from ``label_table``.
    """
    hyp_index = {label: i + 1 for i, label in enumerate(mandatory_hyps)}
    label_table: List[str] = []
    label_index: Dict[str, int] = {}
    base = len(mandatory_hyps)

    chunks: List[str] = []
    for tok in rpn:
        if tok in hyp_index:
            idx = hyp_index[tok]
        else:
            idx = label_index.get(tok)
            if idx is None:
                label_table.append(tok)
                idx = base + len(label_table)
                label_index[tok] = idx
        chunks.append(encode_compressed_index(idx))
    return label_table, "".join(chunks)


def mandatory_f_hyps(w: Wff, extra_vars: Set[str] | None = None) -> List[str]:
    """Return mandatory ``$f`` labels ordered by database declaration order."""
    used = wff_vars(w)
    if extra_vars:
        used |= extra_vars
    return [VAR_HYP[v] for v in VAR_ORDER if v in used]


def wrap_tokens(tokens: Sequence[str], width: int = 78, indent: str = "  ") -> List[str]:
    lines: List[str] = []
    cur = indent
    for tok in tokens:
        if len(cur) > len(indent) and len(cur) + 1 + len(tok) > width:
            lines.append(cur)
            cur = indent + tok
        elif len(cur) == len(indent):
            cur = indent + tok
        else:
            cur += " " + tok
    if len(cur) > len(indent):
        lines.append(cur)
    return lines


def format_theorem(
    label: str,
    w: Wff,
    rpn: Sequence[str],
    compressed: bool,
    extra_e_hyps: Sequence[Tuple[str, Set[str]]] = (),
) -> List[str]:
    stmt_tokens = [label, "$p", "|-", *wff_tokens(w), "$="]
    lines = wrap_tokens(stmt_tokens, width=78, indent="")
    if compressed:
        extra_vars: Set[str] = set()
        for _, vs in extra_e_hyps:
            extra_vars |= vs
        mand = mandatory_f_hyps(w, extra_vars) + [lbl for lbl, _ in extra_e_hyps]
        table, letters = compress_proof(rpn, mand)
        header = ["(", *table, ")"]
        lines.extend(wrap_tokens(header, width=78, indent="  "))
        for i in range(0, len(letters), 76):
            piece = letters[i : i + 76]
            if i + 76 >= len(letters):
                lines.append("  " + piece + " $.")
            else:
                lines.append("  " + piece)
    else:
        proof_lines = wrap_tokens([*rpn, "$."], width=78, indent="  ")
        lines.extend(proof_lines)
    return lines


def _random_wff(rng: random.Random, depth: int) -> Wff:
    if depth <= 0:
        return wvar(rng.choice(VAR_ORDER))
    choice = rng.random()
    if choice < 0.25:
        return wnot(_random_wff(rng, depth - 1))
    left_d = depth - 1 if rng.random() < 0.65 else rng.randint(0, depth - 1)
    right_d = depth - 1 if left_d < depth - 1 else rng.randint(0, depth - 1)
    return wimp(_random_wff(rng, left_d), _random_wff(rng, right_d))


def _build_theorem(rng: random.Random, idx: int) -> Proof:
    """Build a varied, valid propositional theorem with a non-trivial proof."""
    a = _random_wff(rng, rng.choice((1, 2, 2, 3)))
    b = _random_wff(rng, rng.choice((1, 1, 2)))
    c = _random_wff(rng, rng.choice((0, 1, 2)))

    kind = idx % 6
    if kind == 0:
        pf = mk_a1i(b, mk_id(a))
        pf = mk_a1i(c, pf)
        return mk_syl(mk_ax1(a, a), mk_a1i(wimp(a, a), pf))
    if kind == 1:
        pf1 = mk_ax1(a, b)
        pf2 = mk_ax2(a, b, a)
        return mk_syl(pf1, mk_a1i(wimp(b, a), mk_mp(pf1, pf2)))
    if kind == 2:
        p1 = mk_id(a)
        p2 = mk_a1i(a, mk_a1i(a, mk_ax1(b, c)))
        return mk_mpd(p1, p2)
    if kind == 3:
        p1 = mk_ax3(a, b)
        p2 = mk_a1i(wimp(b, a), mk_id(c))
        return mk_syl(p1, p2)
    if kind == 4:
        p1 = mk_ax1(a, wimp(b, c))
        p2 = mk_a2i(p1)
        return mk_syl(mk_id(wimp(a, wimp(b, c))), p2)
    # kind == 5: deeper chain with multiple mpd/syl/a1i applications
    base = mk_id(a)
    step1 = mk_a1i(b, base)
    step2 = mk_syl(mk_ax1(b, c), mk_a1i(wimp(c, b), step1))
    step3 = mk_a1i(c, mk_a1i(wimp(a, c), step2))
    return mk_mpd(mk_ax1(c, a), step3)


def _header_lines() -> List[str]:
    ph, ps, ch = wvar("ph"), wvar("ps"), wvar("ch")
    id_pf = mk_mp(
        mk_ax1(ph, ph),
        mk_mp(mk_ax1(ph, wimp(ph, ph)), mk_ax2(ph, wimp(ph, ph), ph)),
    )
    a1i_pf = mk_mp((ph, ["a1i.1"]), mk_ax1(ph, ps))
    a2i_pf = mk_mp((wimp(ph, wimp(ps, ch)), ["a2i.1"]), mk_ax2(ph, ps, ch))
    mpd_pf = mk_mp(
        (wimp(ph, ps), ["mpd.1"]),
        mk_a2i((wimp(ph, wimp(ps, ch)), ["mpd.2"])),
    )
    syl_pf = mk_mpd(
        (wimp(ph, ps), ["syl.1"]),
        mk_a1i(ph, (wimp(ps, ch), ["syl.2"])),
    )

    lines = [
        "$( Synthetic Metamath benchmark database generated by perf/synthetic.py.",
        f"   Generator version: {GENERATOR_VERSION} $)",
        "",
        "$c wff |- ( ) -> -. $.",
        "$v ph ps ch th ta et $.",
        "",
        "wph $f wff ph $.",
        "wps $f wff ps $.",
        "wch $f wff ch $.",
        "wth $f wff th $.",
        "wta $f wff ta $.",
        "wet $f wff et $.",
        "",
        "wi $a wff ( ph -> ps ) $.",
        "wn $a wff -. ph $.",
        "",
        "$( Classical propositional calculus axioms (Lukasiewicz). $)",
        "ax-1 $a |- ( ph -> ( ps -> ph ) ) $.",
        "ax-2 $a |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $.",
        "ax-3 $a |- ( ( -. ph -> -. ps ) -> ( ps -> ph ) ) $.",
        "",
        "${",
        "  ax-mp.1 $e |- ph $.",
        "  ax-mp.2 $e |- ( ph -> ps ) $.",
        "  ax-mp $a |- ps $.",
        "$}",
        "",
        "$( Foundational helper theorems used by generated proofs. $)",
        *format_theorem("id", id_pf[0], id_pf[1], compressed=False),
        "",
        "${",
        "  a1i.1 $e |- ph $.",
        *("  " + ln for ln in format_theorem("a1i", a1i_pf[0], a1i_pf[1], compressed=False)),
        "$}",
        "",
        "${",
        "  a2i.1 $e |- ( ph -> ( ps -> ch ) ) $.",
        *("  " + ln for ln in format_theorem("a2i", a2i_pf[0], a2i_pf[1], compressed=False)),
        "$}",
        "",
        "${",
        "  mpd.1 $e |- ( ph -> ps ) $.",
        "  mpd.2 $e |- ( ph -> ( ps -> ch ) ) $.",
        *("  " + ln for ln in format_theorem("mpd", mpd_pf[0], mpd_pf[1], compressed=False)),
        "$}",
        "",
        "${",
        "  syl.1 $e |- ( ph -> ps ) $.",
        "  syl.2 $e |- ( ps -> ch ) $.",
        *("  " + ln for ln in format_theorem("syl", syl_pf[0], syl_pf[1], compressed=False)),
        "$}",
        "",
    ]
    return lines


def generate_synthetic_db(
    path: Path | str,
    num_theorems: int,
    include_compressed: bool = True,
    seed: int = 42,
) -> Path:
    """Write a deterministic, valid Metamath database to ``path``."""
    out_path = Path(path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)

    lines = _header_lines()
    block_size = 50
    in_block = False

    for i in range(num_theorems):
        if i % block_size == 0:
            if in_block:
                lines.append("$}")
                lines.append("")
            lines.append(f"$( Synthetic section {i // block_size + 1}. $)")
            lines.append("${")
            if (i // block_size) % 2 == 0:
                lines.append("  $d ph ps ch $.")
            else:
                lines.append("  $d th ta et $.")
            in_block = True

        # Periodically include a scoped $e hypothesis block for variety.
        if i % block_size == block_size - 1 and (i // block_size) % 3 == 0:
            hyp_wff = wimp(wvar("ph"), wvar("ps"))
            e_label = f"sec{i // block_size + 1}.h1"
            thm_wff = wimp(wvar("ph"), wimp(wvar("ch"), wvar("ps")))
            # Prove |- ( ph -> ( ch -> ps ) ) via syl from h1 and ax-1.
            thm_pf = mk_syl((hyp_wff, [e_label]), mk_ax1(wvar("ps"), wvar("ch")))
            lines.append("  ${")
            lines.append(f"    {e_label} $e |- ( ph -> ps ) $.")
            use_comp = include_compressed and (i % 10 < 7)
            for ln in format_theorem(
                f"thm_{i:05d}",
                thm_wff,
                thm_pf[1],
                compressed=use_comp,
                extra_e_hyps=((e_label, {"ph", "ps"}),),
            ):
                lines.append("    " + ln)
            lines.append("  $}")
            continue

        stmt, rpn = _build_theorem(rng, i)
        use_comp = include_compressed and (i % 10 < 7)
        for ln in format_theorem(f"thm_{i:05d}", stmt, rpn, compressed=use_comp):
            lines.append("  " + ln)

    if in_block:
        lines.append("$}")
        lines.append("")

    content = "\n".join(lines) + "\n"
    out_path.write_text(content, encoding="ascii")
    return out_path


SYNTH_SPECS = {
    "synth_medium.mm": {
        "num_theorems": 600,
        "include_compressed": False,
        "seed": 1001,
    },
    "synth_large.mm": {
        "num_theorems": 4000,
        "include_compressed": True,
        "seed": 2002,
    },
}


def _spec_stamp(name: str, spec: dict) -> str:
    payload = (
        f"v={GENERATOR_VERSION}|name={name}|n={spec['num_theorems']}|"
        f"comp={spec['include_compressed']}|seed={spec['seed']}"
    )
    return hashlib.sha256(payload.encode("ascii")).hexdigest()[:16]


def ensure_synthetic_dbs(cache_dir: Path | str) -> Dict[str, Path]:
    """Ensure cached synthetic benchmark databases exist and return their paths."""
    cache = Path(cache_dir)
    cache.mkdir(parents=True, exist_ok=True)
    result: Dict[str, Path] = {}
    for name, spec in SYNTH_SPECS.items():
        db_path = cache / name
        stamp_path = cache / f"{name}.stamp"
        expected = _spec_stamp(name, spec)
        if db_path.is_file() and stamp_path.is_file():
            if stamp_path.read_text(encoding="ascii").strip() == expected:
                result[name] = db_path
                continue
        tmp_path = cache / f"{name}.tmp.{os.getpid()}"
        generate_synthetic_db(
            tmp_path,
            num_theorems=spec["num_theorems"],
            include_compressed=spec["include_compressed"],
            seed=spec["seed"],
        )
        os.replace(tmp_path, db_path)
        stamp_path.write_text(expected + "\n", encoding="ascii")
        result[name] = db_path
    return result


if __name__ == "__main__":
    default_cache = Path(__file__).resolve().parent / ".cache"
    paths = ensure_synthetic_dbs(default_cache)
    for k, v in paths.items():
        print(f"{k}: {v} ({v.stat().st_size:,} bytes)")
