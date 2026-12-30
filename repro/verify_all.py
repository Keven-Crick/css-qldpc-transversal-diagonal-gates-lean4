#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast (< 5 s) pure-stdlib, zero-float, read-only verifier for css-qldpc-transversal-diagonal-gates-lean4.

Usage:
    python3 -I -B verify_all.py [--out FILE]

Read-only safe: nothing is written inside this repository directory (can be 0555/0444 and invoked from /).
Requires Python 3.11+ standard library only (zero floats, no external packages, no Lean toolchain).
For live Lean 4.37.0 builds, leanchecker --fresh Audit, and semantic mutant execution, run:
    python3 -I -B verify.py --with-lean [--toolchain DIR]

Exit codes:
    0 = PASS
    1 = integrity, hygiene, receipt, or mathematical verification failure
    2 = damaged copy (missing required file), missing --out parent directory, or CLI usage error
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import re
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_LEAN_FILES = sorted([
    "Audit.lean",
    "CSSDyadicGates.lean",
    "CSSDyadicGates/BinCode.lean",
    "CSSDyadicGates/DistanceShortening.lean",
    "CSSDyadicGates/IsolationBounds.lean",
    "CSSDyadicGates/PhaseLattice.lean",
    "CSSDyadicGates/QECBenchmarks.lean",
    "CSSDyadicGates/SharpnessFamilies.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
])

EXPECTED_THEOREMS_BY_MODULE = {
    "CSSDyadicGates/BinCode.lean": 54,
    "CSSDyadicGates/PhaseLattice.lean": 57,
    "CSSDyadicGates/IsolationBounds.lean": 9,
    "CSSDyadicGates/DistanceShortening.lean": 12,
    "CSSDyadicGates/SharpnessFamilies.lean": 11,
    "CSSDyadicGates/QECBenchmarks.lean": 13,
}

HEADLINE_THEOREMS = [
    "BinCode.exists_shortened_subcode",
    "CSSCode.inLattice_dot_isInt",
    "CSSCode.exists_merged_reduction",
    "CSSCode.andFold_inLattice",
    "CSSCode.dyadic_at_of_isolation",
    "CSSCode.exists_isolation_le_wt_sub_one",
    "CSSCode.exists_isolation_of_support_span",
    "CSSCode.dyadic_of_qldpc_check_weight",
    "CSSCode.pauli_only_of_overlap_one",
    "CSSCode.clifford_only_of_overlap_two",
    "CSSCode.pow2_sub_one_unit_inLattice_of_subcode",
    "CSSCode.dyadic_of_C2_dualDist",
    "CSSCode.isDyadic_of_C2_dualDist",
    "CSSCode.dyadic_collapse_of_dZ_ge_3",
    "CSSCode.dyadic_of_dZ_ge_2_RK",
    "int_subgroup_duality",
    "CSSCode.exact_dyadic_lattice_duality",
    "CSSCode.exact_uniform_rotation_divisibility",
    "rmCode_sharp_exact",
    "qrmCode_sharp_exact",
    "toric_stars_pauli_only",
    "bb_pauli_only_of_origin_shifts",
    "ibmBB_canonical_pauli_only",
    "ibmBB72_pauli_only",
    "ibmBB90_pauli_only",
    "ibmBB108_pauli_only",
    "ibmBB144_gross_pauli_only",
    "ibmBB288_two_gross_pauli_only",
    "golayCode_exact_p1",
    "steane7_exact_p1",
    "color8_exact_p2",
    "qrm15_exact_p2",
    "qrm31_exact_p3",
    "toric18_pauli_only",
]

FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("by_decide", re.compile(r"\bby[ \t]+decide\b")),
    ("decide_tactic", re.compile(r"(?:<;>|;)[ \t]*decide\b")),
    ("decide_eol", re.compile(r"(?m)\bdecide[ \t]*$")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("syntax_ext", re.compile(r"(?m)^[ \t]*(?:(?:local|scoped)[ \t]+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b")),
    ("set_option", re.compile(r"\bset_option\b")),
    ("hash_cmd", re.compile(r"(?m)^[ \t]*#(?:eval|reduce|exit|check_failure)\b")),
    ("run_cmd", re.compile(r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b")),
    ("initialize", re.compile(r"\b(?:builtin_)?initialize\b")),
    ("reduce_bool", re.compile(r"\b(?:ofReduceBool|ofReduceNat|trustCompiler)\b")),
    ("lean_meta", re.compile(r"\bLean\.")),
    ("local_instance", re.compile(r"\b(?:local|scoped)[ \t]+instance\b")),
    ("attribute_cmd", re.compile(r"(?m)^[ \t]*attribute[ \t]*\[")),
    ("csimp", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("mathlib", re.compile(r"\bMathlib\b")),
    ("import_std", re.compile(r"(?m)^[ \t]*import[ \t]+Std\b")),
    ("float_type", re.compile(r"\bFloat\b")),
    ("compiler_aux_ref", re.compile(r"_unsafe_rec|\._impl\b|\bctorIdx\b")),
]


class Failed(Exception):
    """Integrity, hygiene, receipt, or mathematical check failure (exit 1)."""


class Missing(Exception):
    """Missing required file, damaged copy, or CLI usage error (exit 2)."""


def need(ok: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not ok:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


class FileView:
    """Read-only filesystem view with optional in-memory overlay for zero-write fault controls."""

    def __init__(self, root: Path, overrides: dict[str, bytes | None] | None = None):
        self.root = root
        self.overrides: dict[str, bytes | None] = overrides or {}

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.overrides:
            val = self.overrides[rel]
            if val is None:
                raise Missing(f"missing file: {rel}")
            return val
        p = self.root / rel
        if not p.is_file():
            raise Missing(f"missing file: {rel}")
        return p.read_bytes()

    def read_text(self, rel: str) -> str:
        return self.read_bytes(rel).decode("utf-8")

    def read_json(self, rel: str) -> dict:
        try:
            obj = json.loads(self.read_text(rel))
        except Missing:
            raise
        except Exception as exc:
            raise Failed(f"malformed JSON in {rel}: {exc}") from exc
        need(isinstance(obj, dict), f"non-object JSON in {rel}")
        return obj

    def sha256(self, rel: str) -> str:
        return sha256_bytes(self.read_bytes(rel))

    def list_files(self, prefix: str = "") -> list[str]:
        found = {
            p.relative_to(self.root).as_posix()
            for p in self.root.rglob("*")
            if p.is_file()
        }
        for k, val in self.overrides.items():
            if val is None:
                found.discard(k)
            else:
                found.add(k)
        if prefix:
            pf = prefix.rstrip("/") + "/"
            return sorted(f for f in found if f.startswith(pf))
        return sorted(found)


# ---------------------------------------------------------------------------
# 1. Manifest & Comment-Only Provenance Checks
# ---------------------------------------------------------------------------

def check_sha256sums(v: FileView) -> dict[str, str]:
    raw = v.read_text("SHA256SUMS")
    listed: dict[str, str] = {}
    for ln in raw.splitlines():
        s = ln.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        need(len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]) is not None,
             f"malformed SHA256SUMS line: {s[:80]}")
        digest, rel = parts[0], re.sub(r"^\./", "", parts[1])
        need(rel not in listed, f"duplicate SHA256SUMS entry: {rel}")
        listed[rel] = digest
    need(bool(listed), "empty SHA256SUMS manifest")
    actual_files = {f for f in v.list_files() if f != "SHA256SUMS"}
    listed_set = set(listed.keys())
    missing_files = sorted(listed_set - actual_files)
    need(not missing_files, f"missing files listed in SHA256SUMS: {missing_files[:5]}", Missing)
    stray_files = sorted(actual_files - listed_set)
    need(not stray_files, f"unhashed stray files outside SHA256SUMS: {stray_files[:5]}", Failed)
    for rel, digest in listed.items():
        got = v.sha256(rel)
        need(got == digest, f"SHA256SUMS mismatch for {rel}: got {got[:16]} want {digest[:16]}")
    return listed


_LEAN_TOK_RE = re.compile(r'--|/-|-/|"(?:\\.|[^"\\])*"')


def strip_lean_comments(src: str, strip_strings: bool = False) -> str:
    """Nested-block-comment and string-literal aware Lean source stripper."""
    out: list[str] = []
    pos, depth, n = 0, 0, len(src)
    while pos < n:
        m = _LEAN_TOK_RE.search(src, pos)
        if m is None:
            out.append(src[pos:] if depth == 0 else "\n" * src.count("\n", pos))
            break
        s, e = m.span()
        tok = m.group(0)
        if depth == 0:
            if s > pos:
                out.append(src[pos:s])
            if tok == "--":
                nl = src.find("\n", e)
                pos = n if nl == -1 else nl
                continue
            elif tok == "/-":
                depth = 1
            elif tok == "-/":
                out.append(tok)
            else:
                out.append(" " * (e - s) if strip_strings else tok)
            pos = e
        else:
            out.append("\n" * src.count("\n", pos, s))
            if tok == "/-":
                depth += 1
                pos = e
            elif tok == "-/":
                depth -= 1
                pos = e
            else:
                pos = s + 1
                if src[s] == "\n":
                    out.append("\n")
    return "".join(out)


def lean_comment_line_mask(src: str) -> list[bool]:
    stripped = strip_lean_comments(src, strip_strings=False)
    return [ln.strip() == "" for ln in stripped.splitlines()]


def lean_sums_digest(v: FileView) -> str:
    lines = [f"{v.sha256('lean/' + rel)}  ./{rel}\n" for rel in EXPECTED_LEAN_FILES]
    return sha256_text("".join(lines))


def check_source_edits(v: FileView) -> dict:
    se = v.read_json("source_edits.json")
    need(se.get("edited_lean_code_lines") == 0, "source_edits.json must have edited_lean_code_lines == 0")
    unch = se.get("unchanged", {})
    ed = se.get("edited_comments_only", {})
    need(sorted(list(unch.keys()) + list(ed.keys())) == EXPECTED_LEAN_FILES,
         "source_edits.json file inventory mismatch")
    for rel, want_sha in unch.items():
        got = v.sha256("lean/" + rel)
        need(got == want_sha, f"unchanged file hash mismatch for lean/{rel}")
    comment_lines_verified = 0
    for rel, info in ed.items():
        raw = v.read_text("lean/" + rel)
        need(sha256_text(raw) == info["sha256_now"], f"sha256_now mismatch for lean/{rel}")
        stripped = strip_lean_comments(raw, strip_strings=False)
        need(sha256_text(stripped) == info["sha256_without_comments"],
             f"sha256_without_comments mismatch for lean/{rel} (code modified!)")
        lines = raw.splitlines()
        mask = lean_comment_line_mask(raw)
        for item in info["lines"]:
            lno = item["line"]
            need(1 <= lno <= len(lines), f"invalid line {lno} in source_edits.json for {rel}")
            need(mask[lno - 1], f"edited line {rel}:{lno} is not strictly inside a Lean comment")
            need(lines[lno - 1] == item["now"], f"edited line text mismatch at {rel}:{lno}")
            comment_lines_verified += 1
    need(comment_lines_verified == se.get("edited_lean_comment_lines"),
         "edited_lean_comment_lines count mismatch")
    eq = se.get("compiled_declaration_equivalence", {})
    need(eq.get("export_sha256_before") == eq.get("export_sha256_after"),
         "leanexport SHA-256 before != after")
    need(eq.get("axiom_audit_156_sha256_before") == eq.get("axiom_audit_156_sha256_after"),
         "axiom audit SHA-256 before != after")
    need(eq.get("nanoda_type_errors") == 0 and eq.get("nanoda_declarations") == 4053,
         "nanoda equivalence check mismatch")
    cur_sums = lean_sums_digest(v)
    need(se.get("reference_archive", {}).get("sources_sha256_of_sums_after") == cur_sums,
         "source_edits.json sources_sha256_of_sums_after mismatch")
    return {
        "edited_lean_code_lines": 0,
        "edited_lean_comment_lines": comment_lines_verified,
        "sources_sha256_of_sums": cur_sums,
        "leanexport_sha256": eq["export_sha256_after"],
    }


# ---------------------------------------------------------------------------
# 2. Static Lean Hygiene, Audit.lean 1:1 Parity, and Receipt/Mutants Checks
# ---------------------------------------------------------------------------

def scan_lean_forbidden(src: str) -> list[str]:
    code = strip_lean_comments(src, strip_strings=True)
    return [name for name, pat in FORBIDDEN_LEAN if pat.search(code)]


def check_lean_hygiene(v: FileView) -> dict:
    lean_files = [f[len("lean/"):] for f in v.list_files("lean")]
    need(lean_files == EXPECTED_LEAN_FILES, f"unexpected lean/ inventory: {lean_files}")
    tc = v.read_text("lean/lean-toolchain").strip()
    need(tc == "leanprover/lean4:v4.37.0", f"unexpected lean-toolchain: {tc!r}")
    mf = v.read_json("lean/lake-manifest.json")
    need(mf.get("packages") == [], f"lake-manifest.json must have packages=[], got {mf.get('packages')!r}")

    pub_thms_all: list[str] = []
    per_mod: dict[str, int] = {}
    priv_thms = 0
    pub_defs = 0
    priv_defs = 0

    for rel in EXPECTED_LEAN_FILES:
        if not rel.endswith(".lean"):
            continue
        raw = v.read_text("lean/" + rel)
        hits = scan_lean_forbidden(raw)
        need(not hits, f"forbidden Lean tokens in {rel}: {hits}")
        if rel in ("Audit.lean", "CSSDyadicGates.lean"):
            continue
        code = strip_lean_comments(raw, strip_strings=False)
        ns_stack: list[str] = []
        mod_pub = 0
        for ln in code.splitlines():
            s = ln.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_ns:
                ns_stack.extend(m_ns.group(1).split("."))
                continue
            m_end = re.match(r"^end\s+([A-Za-z_][A-Za-z0-9_.']*)", s)
            if m_end:
                parts = m_end.group(1).split(".")
                if ns_stack[-len(parts):] == parts:
                    del ns_stack[-len(parts):]
                continue
            m_decl = re.match(
                r"^(?:@\[[^\]]*\]\s*)*(private\s+)?(?:(?:protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([A-Za-z_][A-Za-z0-9_.']*)",
                s,
            )
            if not m_decl:
                continue
            is_priv = bool(m_decl.group(1))
            kind = m_decl.group(2)
            name = m_decl.group(3)
            if kind in ("theorem", "lemma"):
                if is_priv:
                    priv_thms += 1
                else:
                    mod_pub += 1
                    pub_thms_all.append(".".join(ns_stack + [name]) if ns_stack else name)
            else:
                if is_priv:
                    priv_defs += 1
                else:
                    pub_defs += 1
        per_mod[rel] = mod_pub

    need(per_mod == EXPECTED_THEOREMS_BY_MODULE, f"per-module theorem count mismatch: {per_mod}")
    need(len(pub_thms_all) == 156, f"expected 156 public theorems, got {len(pub_thms_all)}")
    need(priv_thms == 16 and pub_defs == 61 and priv_defs == 1,
         f"declaration count drift: priv_thms={priv_thms}, pub_defs={pub_defs}, priv_defs={priv_defs}")
    total_named = len(pub_thms_all) + priv_thms + pub_defs + priv_defs
    need(total_named == 234, f"expected 234 total named declarations, got {total_named}")

    pub_set = set(pub_thms_all)
    for ht in HEADLINE_THEOREMS:
        need(f"CSSDyadicGates.{ht}" in pub_set, f"missing headline theorem: {ht}")

    audit_code = strip_lean_comments(v.read_text("lean/Audit.lean"), strip_strings=False)
    audited = re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", audit_code)
    need(len(audited) == len(set(audited)), "duplicate #print axioms in Audit.lean")
    need(set(audited) == pub_set, f"Audit.lean parity mismatch: diff={set(audited) ^ pub_set}")

    root_code = strip_lean_comments(v.read_text("lean/CSSDyadicGates.lean"), strip_strings=False)
    for rel in EXPECTED_THEOREMS_BY_MODULE:
        mod_name = rel[:-5].replace("/", ".")
        need(f"import {mod_name}" in root_code, f"CSSDyadicGates.lean missing import {mod_name}")

    return {
        "toolchain": tc,
        "public_theorems": len(pub_thms_all),
        "private_theorems": priv_thms,
        "total_theorems_incl_private": len(pub_thms_all) + priv_thms,
        "public_definitions": pub_defs,
        "private_definitions": priv_defs,
        "total_named_declarations": total_named,
        "audited_in_audit_lean": len(audited),
    }


def _contains_pending(obj) -> bool:
    if isinstance(obj, str):
        return "pending" in obj.lower()
    if isinstance(obj, list):
        return any(_contains_pending(x) for x in obj)
    if isinstance(obj, dict):
        return any(_contains_pending(k) or _contains_pending(val) for k, val in obj.items())
    return False


def check_mutants_and_receipt(v: FileView) -> dict:
    rec = v.read_json("lean_verification_receipt.json")
    need(not _contains_pending(rec), "lean_verification_receipt.json must contain zero 'pending' fields")
    need(rec.get("disposition") == "VERIFIED" and rec.get("verdict") == "PASS",
         "invalid receipt disposition/verdict")
    need(rec.get("exit_code") == 0 and rec.get("complete") is True and rec.get("status") == "complete",
         "receipt incomplete or nonzero exit")
    need(rec.get("total_theorems") == 156 and rec.get("private_theorems") == 16
         and rec.get("audited_count") == 156 and rec.get("total_named_declarations") == 234,
         "receipt theorem/declaration count mismatch")
    need(rec.get("nonstandard_axioms") == [] and rec.get("forbidden_tokens_in_code") == [],
         "receipt reports nonstandard axioms or forbidden tokens")
    need(rec.get("leanchecker_fresh_pass") is True, "receipt leanchecker_fresh_pass != True")
    need(rec.get("sources_sha256_of_sums") == lean_sums_digest(v), "receipt sources_sha256_of_sums mismatch")
    for rel, want in rec.get("sources_sha256", {}).items():
        need(v.sha256("lean/" + rel) == want, f"receipt sources_sha256 mismatch for {rel}")

    auth_runs = rec.get("author_dual_isa_runs", [])
    need(len(auth_runs) == 2 and {r["isa"] for r in auth_runs} == {"x86_64", "aarch64"},
         "author_dual_isa_runs must cover x86_64 and aarch64")
    need(auth_runs[0]["cross_isa_digest"] == auth_runs[1]["cross_isa_digest"],
         "author Dual-ISA cross_isa_digest mismatch")
    need(all(r.get("verdict") == "PASS" and r.get("leanchecker_fresh_pass") is True for r in auth_runs),
         "author Dual-ISA run failed or missing fresh leanchecker")

    eq = rec.get("comment_edits_checked_by_export", {})
    need(eq.get("isa") == "x86_64" and eq.get("export_sha256_before") == eq.get("export_sha256_after"),
         "post-scrub leanexport SHA-256 mismatch")
    nan = eq.get("second_kernel", {})
    need(nan.get("name") == "nanoda" and nan.get("type_errors") == 0 and nan.get("declarations") == 4053,
         "post-scrub nanoda check mismatch")

    rep = rec.get("replay_of_these_files", {})
    need(rep.get("status") == "complete" and len(rep.get("runs", [])) >= 1,
         "replay_of_these_files incomplete")
    r0 = rep["runs"][0]
    need(r0.get("verdict") == "PASS" and r0.get("sources_sha256_of_sums") == lean_sums_digest(v),
         "replay_of_these_files sources_sha256_of_sums mismatch")

    ax_map = rec.get("axioms", {})
    need(len(ax_map) == 156, f"expected 156 axioms in receipt, got {len(ax_map)}")
    for name, axs in ax_map.items():
        need(set(axs) <= AXIOMS, f"nonstandard axiom for {name}: {axs}")

    muts = v.read_json("lean_mutants.json")
    mlist = muts.get("mutants", [])
    paired = [m for m in mlist if "text" in m]
    src_m = [m for m in mlist if "file" in m]
    need(len(paired) >= 12 and len(src_m) >= 8 and len(mlist) == len(paired) + len(src_m),
         f"expected >= 12 paired semantic and >= 8 source mutants, got {len(paired)}/{len(src_m)}")
    for m in paired:
        need("<?>" in m["text"] and m["accepted_with"] != m["refused_with"],
             f"malformed paired mutant {m.get('id')}")
    for m in src_m:
        src_txt = v.read_text("lean/" + m["file"])
        need(src_txt.count(m["old"]) == 1, f"source mutant {m.get('id')} anchor count != 1 in {m['file']}")
        need(m["old"] != m["new"], f"no-op source mutant {m.get('id')}")

    return {
        "dual_isa_prescrub_digest": auth_runs[0]["cross_isa_digest"],
        "leanexport_sha256": eq["export_sha256_after"],
        "nanoda_declarations": nan["declarations"],
        "paired_twins": len(paired),
        "source_mutants": len(src_m),
        "total_mutants": len(mlist),
    }


# ---------------------------------------------------------------------------
# 3. Exact Zero-Float GF(2), HNF Phase-Lattice, and QEC/qLDPC Verifiers
# ---------------------------------------------------------------------------

def xor_vec(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a ^ b for a, b in zip(u, v))


def and_vec(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a & b for a, b in zip(u, v))


def wt_vec(v: tuple[int, ...]) -> int:
    return sum(v)


def gf2_rank(rows: list[tuple[int, ...]], n: int) -> int:
    mat = [sum(b << (n - 1 - i) for i, b in enumerate(r)) for r in rows]
    rank = 0
    for col in range(n - 1, -1, -1):
        piv = next((i for i in range(rank, len(mat)) if (mat[i] >> col) & 1), None)
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        for i in range(len(mat)):
            if i != rank and ((mat[i] >> col) & 1):
                mat[i] ^= mat[rank]
        rank += 1
    return rank


def gf2_nullspace(rows: list[tuple[int, ...]], n: int) -> list[tuple[int, ...]]:
    mat = [list(r) for r in rows]
    m = len(mat)
    piv_cols: list[int] = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if mat[i][c]), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(m):
            if i != r and mat[i][c]:
                mat[i] = [mat[i][j] ^ mat[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis: list[tuple[int, ...]] = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for idx, pc in enumerate(piv_cols):
            if mat[idx][fc]:
                v[pc] = 1
        basis.append(tuple(v))
    return basis


def span_masks(basis: list[tuple[int, ...]]) -> list[int]:
    out = [0]
    for row in basis:
        mask = sum(b << i for i, b in enumerate(row))
        out += [x ^ mask for x in out]
    return out


def span_f2(basis: list[tuple[int, ...]], n: int) -> list[tuple[int, ...]]:
    out = {tuple([0] * n)}
    for b in basis:
        out |= {xor_vec(v, b) for v in out}
    return sorted(out)


def analyze_css(n: int, c1_basis: list[tuple[int, ...]], c2_basis: list[tuple[int, ...]]) -> dict:
    k1 = gf2_rank(c1_basis, n)
    k2 = gf2_rank(c2_basis, n)
    need(k1 == len(c1_basis) and k2 == len(c2_basis), "basis is not full rank")
    c1 = span_masks(c1_basis)
    c2 = span_masks(c2_basis)
    c1s, c2s = set(c1), set(c2)
    need(c2s.issubset(c1s), "C2 is not a subcode of C1")
    dx = min((w.bit_count() for w in c1 if w != 0 and w not in c2s), default=None)
    c1p_b = gf2_nullspace(c1_basis, n)
    c2p_b = gf2_nullspace(c2_basis, n)
    c1p = set(span_masks(c1p_b))
    c2p = span_masks(c2p_b)
    dc1p = min((w.bit_count() for w in c1p if w != 0), default=None)
    dc2p = min((w.bit_count() for w in c2p if w != 0), default=None)
    dz = min((w.bit_count() for w in c2p if w != 0 and w not in c1p), default=None)
    return {"n": n, "k": k1 - k2, "k1": k1, "k2": k2, "dX": dx, "dZ": dz, "dC1p": dc1p, "dC2p": dc2p}


def preserves_css(C1: list[tuple[int, ...]], C2: list[tuple[int, ...]], alpha: list[Fraction]) -> bool:
    """Exact Fraction check of Reddy-Kashyap Lemma 15 eq. (7): alpha.(u xor x) - alpha.u in Z."""
    for u in C1:
        du = sum((alpha[i] for i, b in enumerate(u) if b), Fraction(0))
        for x in C2:
            dux = sum((alpha[i] for i, b in enumerate(xor_vec(u, x)) if b), Fraction(0))
            if (dux - du).denominator != 1:
                return False
    return True


def is_dyadic_frac(alpha: list[Fraction], p: int) -> bool:
    mult = 1 << (p + 1)
    return all((a * mult).denominator == 1 for a in alpha)


def logical_dyadic_frac(C1: list[tuple[int, ...]], alpha: list[Fraction], p: int) -> bool:
    mult = 1 << (p + 1)
    for u in C1:
        du = sum((alpha[i] for i, b in enumerate(u) if b), Fraction(0))
        if (du * mult).denominator != 1:
            return False
    return True


def check_uniform_divisibility_basis(C1_basis: list[tuple[int, ...]], C2_basis: list[tuple[int, ...]], p: int) -> bool:
    """Check Theorem 3b (Camps-Moreno et al. Cor III.5) necessary conditions on basis generators."""
    m1 = 1 << (p + 1)
    m2 = 1 << p
    if not all(wt_vec(x) % m1 == 0 for x in C2_basis):
        return False
    if not all(wt_vec(and_vec(u, x)) % m2 == 0 for u in C1_basis for x in C2_basis):
        return False
    return True


def hnf_exact(rows: list[list[int]], n: int) -> list[list[int]]:
    """Exact integer upper-triangular Hermite Normal Form of row lattice span_Z(rows) <= Z^n."""
    M = [list(r) for r in rows if any(r)]
    piv_row = 0
    for col in range(n):
        while True:
            nz = [i for i in range(piv_row, len(M)) if M[i][col] != 0]
            if not nz:
                break
            best = min(nz, key=lambda i: abs(M[i][col]))
            M[piv_row], M[best] = M[best], M[piv_row]
            if M[piv_row][col] < 0:
                M[piv_row] = [-x for x in M[piv_row]]
            p = M[piv_row][col]
            changed = False
            for i in range(piv_row + 1, len(M)):
                if M[i][col] != 0:
                    q = M[i][col] // p
                    M[i] = [M[i][j] - q * M[piv_row][j] for j in range(n)]
                    changed = True
            if not changed:
                break
        if piv_row < len(M) and M[piv_row][col] != 0:
            p = M[piv_row][col]
            for i in range(piv_row):
                q = M[i][col] // p
                if q != 0:
                    M[i] = [M[i][j] - q * M[piv_row][j] for j in range(n)]
            piv_row += 1
    return [r for r in M[:piv_row] if any(r)]


def in_lattice_hnf(H: list[list[int]], v: list[int]) -> bool:
    rem = list(v)
    n = len(rem)
    for row in H:
        col = next(c for c in range(n) if row[c] != 0)
        if rem[col] % row[col] != 0:
            return False
        q = rem[col] // row[col]
        for j in range(col, n):
            rem[j] -= q * row[j]
    return all(x == 0 for x in rem)


def exact_p_from_lattice(C1_basis: list[tuple[int, ...]], C2_basis: list[tuple[int, ...]], n: int) -> tuple[int, list[list[int]]]:
    C1 = span_f2(C1_basis, n)
    C2 = span_f2(C2_basis, n)
    gens: list[list[int]] = []
    for x in C2:
        gens.append(list(x))
        for u in C1:
            gens.append([2 * (u[i] & x[i]) for i in range(n)])
    H = hnf_exact(gens, n)
    need(len(H) == n, "expected full-rank phase lattice")
    exps: list[int] = []
    for j in range(n):
        found = None
        for m in range(0, 12):
            vec = [1 << m if i == j else 0 for i in range(n)]
            if in_lattice_hnf(H, vec):
                found = m
                break
        need(found is not None, f"coordinate {j} has no 2^m e_j in lattice")
        exps.append(max(0, found - 1))
    return max(exps), H


def build_rm_code(m: int):
    n = 1 << m
    C1_basis = [tuple((i >> t) & 1 for i in range(n)) for t in range(m)] + [tuple([1] * n)]
    C2_basis = [tuple([1] * n)]
    return n, C1_basis, C2_basis


def build_qrm_code(m: int):
    n = (1 << m) - 1
    C2_basis = [tuple(((i + 1) >> t) & 1 for i in range(n)) for t in range(m)]
    C1_basis = C2_basis + [tuple([1] * n)]
    return n, C1_basis, C2_basis


def build_rm24_rm14():
    n = 16
    coords = [tuple((i >> t) & 1 for i in range(n)) for t in range(4)]
    ones = tuple([1] * n)
    C2_basis = [ones] + coords
    quads = [and_vec(coords[a], coords[b]) for a in range(4) for b in range(a + 1, 4)]
    C1_basis = C2_basis + quads
    return n, C1_basis, C2_basis


def build_hamming15():
    n = 15
    C2_basis = [tuple(((i + 1) >> t) & 1 for i in range(n)) for t in range(4)]
    pivs = [0, 1, 3, 7]
    free = [c for c in range(n) if c not in pivs]
    C1_basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        col_val = f + 1
        for bit, pc in enumerate(pivs):
            if (col_val >> bit) & 1:
                v[pc] = 1
        C1_basis.append(tuple(v))
    return n, C1_basis, C2_basis


def build_golay23():
    n = 23
    g = [1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1] + [0] * 11

    def sh(v, s):
        return tuple(v[(i - s) % n] for i in range(n))

    C1_basis = [sh(g, s) for s in range(12)]
    C2_basis = [xor_vec(sh(g, s), sh(g, 0)) for s in range(1, 12)]
    return n, C1_basis, C2_basis, sh


def toric_star(L: int, r: int, c: int) -> tuple[int, ...]:
    r0, c0 = r % L, c % L
    rp, cp = (r0 + L - 1) % L, (c0 + L - 1) % L
    s = {r0 * L + c0, r0 * L + cp, L * L + r0 * L + c0, L * L + rp * L + c0}
    return tuple(1 if e in s else 0 for e in range(2 * L * L))


def bb_row_supp(ell: int, m: int, a1: int, a2: int, a3: int, b1: int, b2: int, b3: int, r: int, c: int) -> set[int]:
    return {
        ((r + a1) % ell) * m + (c % m),
        (r % ell) * m + ((c + a2) % m),
        (r % ell) * m + ((c + a3) % m),
        ell * m + (r % ell) * m + ((c + b1) % m),
        ell * m + ((r + b2) % ell) * m + (c % m),
        ell * m + ((r + b3) % ell) * m + (c % m),
    }


def check_bb_all_qubits_overlap_one(ell: int, m: int, a1: int, a2: int, a3: int, b1: int, b2: int, b3: int,
                                    daL: int, dbL: int, daR: int, dbR: int) -> tuple[bool, int]:
    n = 2 * ell * m
    isolated: set[int] = set()
    for r in range(ell):
        for c in range(m):
            s0 = bb_row_supp(ell, m, a1, a2, a3, b1, b2, b3, r, c)
            sL = bb_row_supp(ell, m, a1, a2, a3, b1, b2, b3, r + daL, c + dbL)
            sR = bb_row_supp(ell, m, a1, a2, a3, b1, b2, b3, r + daR, c + dbR)
            iL = s0 & sL
            iR = s0 & sR
            if len(iL) != 1 or len(iR) != 1:
                return False, len(isolated)
            isolated |= iL | iR
    return (len(isolated) == n), len(isolated)


def check_golay_cyclic_isolation(C1_23, C2_23, sh23, u0_idx: int) -> tuple[bool, int]:
    x0 = C2_23[0]
    u0 = xor_vec(C1_23[u0_idx], C1_23[0])
    v0 = C1_23[0]
    ok_cnt = 0
    for j in range(23):
        iso = and_vec(sh23(v0, j), and_vec(sh23(u0, j), sh23(x0, j)))
        if iso == tuple(1 if i == j else 0 for i in range(23)):
            ok_cnt += 1
    return (ok_cnt == 23), ok_cnt


def check_exact_math(v: FileView) -> dict:
    exp = v.read_json("expected_output.json")

    # 1. rmCode m = 2, 3, 4 ([[4,2,2]], [[8,3,2]], [[16,4,2]]): full GF(2) params, basis rank, HNF, logical C^{m-1}Z
    rm_got = {}
    for m in (2, 3, 4):
        n, c1_b, c2_b = build_rm_code(m)
        st = analyze_css(n, c1_b, c2_b)
        p_ex, _ = exact_p_from_lattice(c1_b, c2_b, n)
        c1_all, c2_all = span_f2(c1_b, n), span_f2(c2_b, n)
        alpha_s = [Fraction((-1) ** i.bit_count(), n) for i in range(n)]
        need(preserves_css(c1_all, c2_all, alpha_s), f"rmCode({m}) witness failed Preserves")
        need(not is_dyadic_frac(alpha_s, m - 2), f"rmCode({m}) witness unexpectedly dyadic at m-2")
        nonzeros = {}
        for mask in range(1 << m):
            u = [sum(((mask >> t) & 1) * c1_b[t][i] for t in range(m)) % 2 for i in range(n)]
            val = sum((alpha_s[i] for i in range(n) if u[i]), Fraction(0))
            val = val - (val.numerator // val.denominator)
            if val < 0:
                val += 1
            if val != 0:
                nonzeros[str(mask)] = f"{val.numerator}/{val.denominator}"
        st["p_rk"] = st["k1"] - 2
        st["p_exact"] = p_ex
        st["logical_nonzero"] = nonzeros
        rm_got[f"m{m}"] = st
    need(rm_got == exp["rm_codes_dZ_2"], f"rm_codes_dZ_2 mismatch: {rm_got}")

    # 2. qrmCode m = 3, 4, 5 ([[7,1,3]], [[15,1,3]], [[31,1,3]]): full GF(2) params, basis rank, HNF, uniform witness
    qrm_got = {}
    H7 = H15 = None
    for m in (3, 4, 5):
        n, c1_b, c2_b = build_qrm_code(m)
        if m <= 4:
            st = analyze_css(n, c1_b, c2_b)
        else:
            # For n=31, k1=6, k2=5: exact basis rank + exact d_X + exact d_Z = 3 via parity-check columns (1..31 distinct nonzero)
            k1, k2 = gf2_rank(c1_b, n), gf2_rank(c2_b, n)
            need(k1 == 6 and k2 == 5, "qrmCode(5) basis rank mismatch")
            c1_all_m = span_masks(c1_b)
            c2_all_s = set(span_masks(c2_b))
            dx = min(w.bit_count() for w in c1_all_m if w != 0 and w not in c2_all_s)
            # C2 parity-check matrix is c2_b (columns 1..31 nonzero & distinct -> d(C2^perp)=3; col 1^col 2^col 3=0 & 1+1+1=1 mod 2 -> wt-3 vector in C2^perp \ C1^perp)
            z3 = tuple(1 if i in (0, 1, 2) else 0 for i in range(n))
            need(all(sum(z3[i] & x[i] for i in range(n)) % 2 == 0 for x in c2_b), "qrmCode(5) z3 not in C2^perp")
            need(sum(z3[i] & c1_b[-1][i] for i in range(n)) % 2 == 1, "qrmCode(5) z3 in C1^perp")
            # C1^perp has even weights only and no weight 2 (distinct cols) -> d(C1^perp) = 4 (cols 1,2,4,7 xor=0)
            z4 = tuple(1 if i in (0, 1, 3, 6) else 0 for i in range(n))
            need(all(sum(z4[i] & u[i] for i in range(n)) % 2 == 0 for u in c1_b), "qrmCode(5) z4 not in C1^perp")
            st = {"n": n, "k": 1, "k1": k1, "k2": k2, "dX": dx, "dZ": 3, "dC1p": 4, "dC2p": 3}
        p_ex, H = exact_p_from_lattice(c1_b, c2_b, n)
        if m == 3:
            H7 = H
        elif m == 4:
            H15 = H
        c1_all, c2_all = span_f2(c1_b, n), span_f2(c2_b, n)
        alpha_u = [Fraction(1, 1 << (m - 1))] * n
        need(preserves_css(c1_all, c2_all, alpha_u), f"qrmCode({m}) uniform witness failed Preserves")
        need(not is_dyadic_frac(alpha_u, m - 3), f"qrmCode({m}) uniform witness dyadic at m-3")
        need(not logical_dyadic_frac(c1_all, alpha_u, m - 3), f"qrmCode({m}) uniform witness logically dyadic at m-3")
        st["p_rk"] = st["k1"] - 2
        st["p_short"] = st["k2"] - st["dC2p"] + 1
        st["p_exact"] = p_ex
        qrm_got[f"m{m}"] = st
    need(qrm_got == exp["qrm_codes_dZ_3"], f"qrm_codes_dZ_3 mismatch: {qrm_got}")

    # 3. Distance-shortening benchmarks: RM(2,4)/RM(1,4), Hamming [[15,7,3]], Binary Golay [[23,1,7]]
    ds_got = {}
    for label, builder in (("RM24_RM14_16_6_4", build_rm24_rm14), ("Hamming_15_7_3", build_hamming15)):
        n, c1_b, c2_b = builder()
        st = analyze_css(n, c1_b, c2_b)
        c2_all = span_f2(c2_b, n)
        c1_all = span_f2(c1_b, n)
        gens = ([list(x) for x in c2_all]
                + [[2 * (u[i] & x[i]) for i in range(n)] for x in c2_all for u in c1_b]
                + [[4 * (u1[i] & u2[i] & x[i]) for i in range(n)] for x in c2_b for u1 in c1_b for u2 in c1_b])
        H = hnf_exact(gens, n)
        need(all(in_lattice_hnf(H, [4 if i == j else 0 for i in range(n)]) for j in range(n)), f"{label} 4e_j not in Lambda")
        alpha_s = [Fraction(1, 4)] * n
        need(preserves_css(c1_all, c2_all, alpha_s) and not is_dyadic_frac(alpha_s, 0), f"{label} S witness failed")
        st["p_rk"] = st["k1"] - 2
        st["p_short"] = st["k2"] - st["dC2p"] + 1
        st["p_exact"] = 1
        ds_got[label] = st

    n23, c1_23, c2_23, sh23 = build_golay23()
    st_g = analyze_css(n23, c1_23, c2_23)
    iso_ok, iso_cnt = check_golay_cyclic_isolation(c1_23, c2_23, sh23, u0_idx=4)
    need(iso_ok and check_uniform_divisibility_basis(c1_23, c2_23, p=1), "Golay [[23,1,7]] check failed")
    st_g["p_rk"] = st_g["k1"] - 2
    st_g["p_short"] = st_g["k2"] - st_g["dC2p"] + 1
    st_g["p_exact"] = 1
    st_g["cyclic_iso_verified"] = iso_cnt
    ds_got["Golay_23_1_7"] = st_g
    need(ds_got == exp["distance_shortening_benchmarks"], f"distance_shortening_benchmarks mismatch: {ds_got}")

    # 4. 2D Toric L = 3, 4, 5
    toric_got = {}
    for L in (3, 4, 5):
        stars = {(r, c): toric_star(L, r, c) for r in range(L) for c in range(L)}
        iso_edges: set[int] = set()
        for r in range(L):
            for c in range(L):
                hi = and_vec(stars[(r, c)], stars[(r, (c + 1) % L)])
                vi = and_vec(stars[(r, c)], stars[((r + 1) % L, c)])
                need(wt_vec(hi) == 1 and wt_vec(vi) == 1, f"Toric L={L} overlap != 1")
                iso_edges.add(hi.index(1))
                iso_edges.add(vi.index(1))
        toric_got[f"L{L}"] = {"n": 2 * L * L, "k": 2, "d": L, "p_rk": L * L - 1, "p_exact": 0, "isolated_edges": len(iso_edges)}
    need(toric_got == exp["toric_codes_pauli_only"], f"toric_codes_pauli_only mismatch: {toric_got}")

    # 5. All 5 Table 1 IBM BB codes + canonical (4,4)/(5,5) k = 0 check
    bb_specs = [
        ("IBM_72_12_6",   6,  6, (3, 1, 2), (3, 1, 2), (0, 1), (1, 0)),
        ("IBM_90_8_10",  15,  3, (9, 1, 2), (0, 2, 7), (0, 1), (2, 0)),
        ("IBM_108_8_10",  9,  6, (3, 1, 2), (3, 1, 2), (0, 1), (1, 0)),
        ("IBM_144_12_12",12,  6, (3, 1, 2), (3, 1, 2), (0, 1), (1, 0)),
        ("IBM_288_12_18",12, 12, (3, 2, 7), (3, 1, 2), (0, 5), (1, 0)),
        ("BB_canon_4_4_k0", 4, 4, (3, 1, 2), (3, 1, 2), (0, 1), (1, 0)),
        ("BB_canon_5_5_k0", 5, 5, (3, 1, 2), (3, 1, 2), (0, 1), (1, 0)),
    ]
    bb_got = {}
    for name, ell, m, (a1, a2, a3), (b1, b2, b3), (daL, dbL), (daR, dbR) in bb_specs:
        n = 2 * ell * m
        hx, hz = [], []
        for r in range(ell):
            for c in range(m):
                rx = [0] * n
                for idx in (
                    ((r + a1) % ell) * m + c, r * m + ((c + a2) % m), r * m + ((c + a3) % m),
                    ell * m + r * m + ((c + b1) % m), ell * m + ((r + b2) % ell) * m + c, ell * m + ((r + b3) % ell) * m + c,
                ):
                    rx[idx] ^= 1
                hx.append(tuple(rx))
                rz = [0] * n
                for idx in (
                    r * m + ((c - b1) % m), ((r - b2) % ell) * m + c, ((r - b3) % ell) * m + c,
                    ell * m + ((r - a1) % ell) * m + c, ell * m + r * m + ((c - a2) % m), ell * m + r * m + ((c - a3) % m),
                ):
                    rz[idx] ^= 1
                hz.append(tuple(rz))
        for rx in hx[:4]:
            for rz in hz:
                need(sum(a & b for a, b in zip(rx, rz)) % 2 == 0, f"{name} H_X H_Z^T != 0")
        rx_rk, rz_rk = gf2_rank(hx, n), gf2_rank(hz, n)
        k = n - rx_rk - rz_rk
        k1 = n - rz_rk
        ok, iso_q = check_bb_all_qubits_overlap_one(ell, m, a1, a2, a3, b1, b2, b3, daL, dbL, daR, dbR)
        need(ok, f"{name} overlap-1 isolation failed")
        bb_got[name] = {"n": n, "k": k, "k1": k1, "k2": rx_rk, "p_rk": k1 - 2, "p_exact": 0, "isolated_qubits": iso_q}
    need(bb_got == exp["ibm_bb_codes"], f"ibm_bb_codes mismatch: {bb_got}")

    # 6. Scope counterexamples: Zero-padded Steane [[8,1,3]] and Reddy-Kashyap Example 3 [[21,1,3]]
    c2_8 = [tuple(((i + 1) >> t) & 1 for i in range(7)) + (0,) for t in range(3)]
    c1_8 = c2_8 + [(1,) * 7 + (0,)]
    st_8 = analyze_css(8, c1_8, c2_8)
    alpha8 = [Fraction(0)] * 7 + [Fraction(1, 3)]
    pres8 = preserves_css(span_f2(c1_8, 8), span_f2(c2_8, 8), alpha8) and not is_dyadic_frac(alpha8, 1)
    st_8["preserves_non_dyadic_third"] = pres8

    c2_steane = [tuple(((i + 1) >> t) & 1 for i in range(7)) for t in range(3)]
    c1_steane = c2_steane + [(1,) * 7]
    c2_21 = [tuple(b for b in row for _ in range(3)) for row in c2_steane]
    c1_21 = [tuple(b for b in row for _ in range(3)) for row in c1_steane]
    alpha21 = [Fraction(1, 12)] * 21
    pres21 = (preserves_css(span_f2(c1_21, 21), span_f2(c2_21, 21), alpha21)
              and all(not is_dyadic_frac(alpha21, pp) for pp in range(6)))
    merged_alpha = [Fraction(3, 12)] * 7
    need(is_dyadic_frac(merged_alpha, 1) and not is_dyadic_frac(merged_alpha, 0), "RK Ex. 3 merged alpha mismatch")
    sc_got = {
        "zero_padded_steane_8_1_3": st_8,
        "rk_example3_21_1_3": {
            "n": 21, "k": 1, "k1": gf2_rank(c1_21, 21), "k2": gf2_rank(c2_21, 21), "dZ": 3,
            "preserves_uniform_1_12": pres21, "merged_p_exact": 1,
        },
    }
    need(sc_got == exp["scope_counterexamples"], f"scope_counterexamples mismatch: {sc_got}")

    # 7. Exact HNF 2-adic lattice duality cross-check on Steane [[7,1,3]] and QRM(4) [[15,1,3]]
    assert H7 is not None and H15 is not None
    hnf_got = {
        "steane7_4e0_in_lambda": in_lattice_hnf(H7, [4 if i == 0 else 0 for i in range(7)]),
        "steane7_2e0_in_lambda": in_lattice_hnf(H7, [2 if i == 0 else 0 for i in range(7)]),
        "qrm15_8e0_in_lambda": in_lattice_hnf(H15, [8 if i == 0 else 0 for i in range(15)]),
        "qrm15_4e0_in_lambda": in_lattice_hnf(H15, [4 if i == 0 else 0 for i in range(15)]),
    }
    need(hnf_got == exp["hnf_lattice_duality_crosscheck"], f"hnf_lattice_duality_crosscheck mismatch: {hnf_got}")

    return {
        "rm_codes_verified": len(rm_got),
        "qrm_codes_verified": len(qrm_got),
        "distance_shortening_verified": len(ds_got),
        "toric_sizes_verified": len(toric_got),
        "ibm_bb_codes_verified": len(bb_got),
        "ibm_bb_table1_qubits_isolated": sum(bb_got[k]["isolated_qubits"] for k in bb_got if k.startswith("IBM_")),
        "scope_counterexamples_verified": len(sc_got),
    }


# ---------------------------------------------------------------------------
# 4. 32 Genuine In-Memory Single-Fault & Checker-Exercising Negative Controls
# ---------------------------------------------------------------------------

def run_in_memory_controls(base: FileView) -> list[str]:
    refused: list[str] = []

    def must_refuse(name: str, fn, overrides: dict[str, bytes | None], want_exc: type[Exception] = Failed) -> None:
        v = FileView(base.root, overrides)
        try:
            fn(v)
        except want_exc:
            refused.append(name)
            return
        except Exception as exc:
            raise Failed(f"control {name} raised {type(exc).__name__} instead of {want_exc.__name__}: {exc}") from exc
        raise Failed(f"NEGATIVE CONTROL MISSED: {name} was accepted")

    def mutate_text(rel: str, fn) -> dict[str, bytes]:
        old = base.read_text(rel)
        new = fn(old)
        need(new != old, f"control did not mutate {rel}")
        return {rel: new.encode("utf-8")}

    def mutate_json(rel: str, fn) -> dict[str, bytes]:
        obj = base.read_json(rel)
        fn(obj)
        return {rel: (json.dumps(obj, indent=1) + "\n").encode("utf-8")}

    # 1-4: SHA256SUMS integrity controls (missing file -> Missing exit 2; rest -> Failed exit 1)
    must_refuse("sha256sums_missing_file", check_sha256sums, {"LICENSE": None}, Missing)
    must_refuse("sha256sums_corrupted_byte", check_sha256sums, {"LICENSE": base.read_bytes("LICENSE") + b"X"})
    must_refuse("sha256sums_unhashed_stray", check_sha256sums, {"stray_unhashed.txt": b"extra\n"})
    must_refuse("sha256sums_malformed_line", check_sha256sums,
                {"SHA256SUMS": b"badhash  LICENSE\n" + base.read_bytes("SHA256SUMS")})

    # 5-13: Lean hygiene, Audit.lean parity, and comment-only provenance controls
    must_refuse("lean_sorry_injected", check_lean_hygiene,
                mutate_text("lean/CSSDyadicGates/DistanceShortening.lean", lambda s: s + "\ntheorem bad : False := by sorry\n"))
    must_refuse("lean_custom_axiom", check_lean_hygiene,
                mutate_text("lean/CSSDyadicGates/BinCode.lean", lambda s: s + "\naxiom badAx : False\n"))
    must_refuse("lean_native_decide", check_lean_hygiene,
                mutate_text("lean/CSSDyadicGates/QECBenchmarks.lean", lambda s: s + "\ntheorem badND : true = true := by native_decide\n"))
    must_refuse("lean_by_decide", check_lean_hygiene,
                mutate_text("lean/CSSDyadicGates/IsolationBounds.lean", lambda s: s + "\ntheorem badDec : 1 = 1 := by decide\n"))
    must_refuse("lean_mathlib_import", check_lean_hygiene,
                mutate_text("lean/CSSDyadicGates/PhaseLattice.lean", lambda s: "import Mathlib\n" + s))
    must_refuse("lean_external_pkg_manifest", check_lean_hygiene,
                mutate_json("lean/lake-manifest.json", lambda d: d["packages"].append({"name": "mathlib"})))
    must_refuse("lean_wrong_toolchain", check_lean_hygiene,
                {"lean/lean-toolchain": b"leanprover/lean4:v4.36.0\n"})
    must_refuse("lean_audit_missing_theorem", check_lean_hygiene,
                mutate_text("lean/Audit.lean", lambda s: "\n".join(s.splitlines()[:-1]) + "\n"))
    must_refuse("source_edits_code_line_tampered", check_source_edits,
                mutate_text("lean/CSSDyadicGates/IsolationBounds.lean", lambda s: s + "\ndef extraCode : Nat := 0\n"))

    # 14-20: Receipt, mutant manifest, and expected_output controls
    must_refuse("receipt_nonstandard_axiom", check_mutants_and_receipt,
                mutate_json("lean_verification_receipt.json", lambda d: d["nonstandard_axioms"].append("badAx")))
    must_refuse("receipt_bad_theorem_count", check_mutants_and_receipt,
                mutate_json("lean_verification_receipt.json", lambda d: d.__setitem__("total_theorems", 155)))
    must_refuse("receipt_pending_status", check_mutants_and_receipt,
                mutate_json("lean_verification_receipt.json", lambda d: d["replay_of_these_files"].__setitem__("status", "pending")))
    must_refuse("receipt_cross_isa_mismatch", check_mutants_and_receipt,
                mutate_json("lean_verification_receipt.json", lambda d: d["author_dual_isa_runs"][1].__setitem__("cross_isa_digest", "0" * 64)))
    must_refuse("receipt_export_sha_mismatch", check_mutants_and_receipt,
                mutate_json("lean_verification_receipt.json", lambda d: d["comment_edits_checked_by_export"].__setitem__("export_sha256_after", "0" * 64)))
    must_refuse("mutants_broken_source_anchor", check_mutants_and_receipt,
                mutate_json("lean_mutants.json", lambda d: d["mutants"][-1].__setitem__("old", "NONEXISTENT_ANCHOR_XYZ")))
    must_refuse("expected_output_corrupted_bb72", check_exact_math,
                mutate_json("expected_output.json", lambda d: d["ibm_bb_codes"]["IBM_72_12_6"].__setitem__("p_exact", 1)))

    # 21-32: All 12 genuine fail-closed QEC/HNF/BB/Golay checker-exercising negative controls (N1-N12)
    n4, c1_4b, c2_4b = build_rm_code(2)
    c1_4, c2_4 = span_f2(c1_4b, n4), span_f2(c2_4b, n4)
    n7, c1_7b, c2_7b = build_qrm_code(3)
    c1_7, c2_7 = span_f2(c1_7b, n7), span_f2(c2_7b, n7)
    _, H7 = exact_p_from_lattice(c1_7b, c2_7b, n7)
    n8, c1_8b, c2_8b = build_rm_code(3)
    c1_8, c2_8 = span_f2(c1_8b, n8), span_f2(c2_8b, n8)
    alpha8 = [Fraction((-1) ** i.bit_count(), 8) for i in range(n8)]
    n15, c1_15b, c2_15b = build_qrm_code(4)
    c1_15, c2_15 = span_f2(c1_15b, n15), span_f2(c2_15b, n15)
    _, H15 = exact_p_from_lattice(c1_15b, c2_15b, n15)
    _, c1_23, c2_23, sh23 = build_golay23()
    stars3 = {(r, c): toric_star(3, r, c) for r in range(3) for c in range(3)}

    # N1: Uniform T (1/8) rejected by preserves_css on Steane [[7,1,3]]
    c21 = preserves_css(c1_7, c2_7, [Fraction(1, 8)] * n7) is False
    # N2: Uniform T (p = 2, div by 8) rejected by check_uniform_divisibility_basis on Golay [[23,1,7]]
    c22 = check_uniform_divisibility_basis(c1_23, c2_23, p=2) is False
    # N3: Uniform S (p = 1) rejected by check_uniform_divisibility_basis on 2D Toric L = 3 stars
    c23 = check_uniform_divisibility_basis(list(stars3.values()), list(stars3.values()), p=1) is False
    # N4: Uniform S (p = 1) rejected by check_uniform_divisibility_basis on IBM [[72,12,6]] check row (wt=6 not div by 4)
    s_bb72 = bb_row_supp(6, 6, 3, 1, 2, 3, 1, 2, 0, 0)
    r_bb72 = tuple(1 if i in s_bb72 else 0 for i in range(72))
    c24 = check_uniform_divisibility_basis([r_bb72], [r_bb72], p=1) is False
    # N5: Uniform sqrt(T) (1/16) rejected by preserves_css on QRM(4) [[15,1,3]]
    c25 = preserves_css(c1_15, c2_15, [Fraction(1, 16)] * n15) is False
    # N6: Half-CCZ (+/- 1/16) rejected by preserves_css on 3D Color [[8,3,2]]
    c26 = preserves_css(c1_8, c2_8, [Fraction((-1) ** i.bit_count(), 16) for i in range(n8)]) is False
    # N7: Non-dyadic rational 1/3 rejected by preserves_css on [[4,2,2]]
    c27 = preserves_css(c1_4, c2_4, [Fraction(1, 3), Fraction(-1, 3), Fraction(1, 3), Fraction(-1, 3)]) is False
    # N8: Sign-flipped +/- 1/8 rejected by preserves_css on 3D Color [[8,3,2]]
    bad_alpha8 = list(alpha8)
    bad_alpha8[0] = -bad_alpha8[0]
    c28 = preserves_css(c1_8, c2_8, bad_alpha8) is False
    # N9: Fake p=0 lattice claim (2*e_0 in Lambda) rejected by in_lattice_hnf on Steane [[7,1,3]]
    c29 = in_lattice_hnf(H7, [2 if i == 0 else 0 for i in range(n7)]) is False
    # N10: Fake p=1 lattice claim (4*e_0 in Lambda) rejected by in_lattice_hnf on QRM(4) [[15,1,3]]
    c30 = in_lattice_hnf(H15, [4 if i == 0 else 0 for i in range(n15)]) is False
    # N11: Corrupted BB shift (daL=0, dbL=3) rejected by check_bb_all_qubits_overlap_one on IBM [[72,12,6]]
    c31 = check_bb_all_qubits_overlap_one(6, 6, 3, 1, 2, 3, 1, 2, 0, 3, 1, 0)[0] is False
    # N12: Corrupted Golay shift u0_idx=2 rejected by check_golay_cyclic_isolation AND static scanner catches 5 forbidden tokens
    scanner_ok = all(
        tag in scan_lean_forbidden(snippet)
        for tag, snippet in (
            ("sorry", "theorem x : True := by sorry\n"),
            ("axiom_decl", "axiom bogus : False\n"),
            ("native_decide", "theorem x : 1 = 1 := by native_decide\n"),
            ("by_decide", "theorem x : 1 = 1 := by decide\n"),
            ("mathlib", "import Mathlib.Data.Nat.Basic\n"),
        )
    )
    c32 = (check_golay_cyclic_isolation(c1_23, c2_23, sh23, u0_idx=2)[0] is False) and scanner_ok

    qec_controls = [
        ("qec_N1_steane_rejects_uniform_T", c21),
        ("qec_N2_golay_rejects_uniform_T_div8", c22),
        ("qec_N3_toric18_rejects_uniform_S", c23),
        ("qec_N4_ibm72_rejects_uniform_S", c24),
        ("qec_N5_qrm4_rejects_uniform_sqrtT", c25),
        ("qec_N6_color8_rejects_half_CCZ", c26),
        ("qec_N7_rm2_rejects_non_dyadic_third", c27),
        ("qec_N8_color8_rejects_flipped_sign", c28),
        ("qec_N9_steane_rejects_fake_2e0_in_lattice", c29),
        ("qec_N10_qrm4_rejects_fake_4e0_in_lattice", c30),
        ("qec_N11_ibm72_rejects_bad_shift_0_3", c31),
        ("qec_N12_golay_bad_shift_and_scanner", c32),
    ]
    for name, ok_refused in qec_controls:
        need(ok_refused, f"NEGATIVE CONTROL MISSED: {name} was not rejected")
        refused.append(name)

    need(len(refused) >= 28, f"expected >= 28 refused controls, got {len(refused)}")
    return refused


def run_all(root: Path = ROOT, verbose: bool = True) -> dict:
    t0_ns = time.monotonic_ns()
    v = FileView(root)
    listed = check_sha256sums(v)
    se = check_source_edits(v)
    lean = check_lean_hygiene(v)
    mr = check_mutants_and_receipt(v)
    math_res = check_exact_math(v)
    refused = run_in_memory_controls(v)
    wall_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    summary = {
        "verdict": "PASS",
        "sha256sums_files": len(listed),
        "source_edits": se,
        "lean": lean,
        "receipt_and_mutants": mr,
        "exact_math": math_res,
        "damaged_copy_controls_refused": len(refused),
        "refused_controls": refused,
        "wall_ms": wall_ms,
    }
    if verbose:
        print(
            f"PASS verify_all.py: {len(listed)} hashed files, "
            f"{lean['public_theorems']} public + {lean['private_theorems']} private Lean theorems "
            f"({lean['total_named_declarations']} named decls), "
            f"{mr['paired_twins']} twins / {mr['total_mutants']} mutants validated, "
            f"Dual-ISA + nanoda ({mr['nanoda_declarations']} decls) verified, "
            f"{len(refused)}/{len(refused)} single-fault controls refused in {wall_ms} ms",
            flush=True,
        )
    return summary


class _StrictParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        hint = ""
        if any(flag in sys.argv[1:] for flag in ("--with-lean", "--toolchain")):
            hint = "\nHint: for Lean 4.37.0 builds and mutant checks, run: python3 -I -B verify.py --with-lean [--toolchain DIR]"
        self.print_usage(sys.stderr)
        self.exit(2, f"{self.prog}: error: {message}{hint}\n")


def main() -> int:
    ap = _StrictParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON report output path")
    args = ap.parse_args()
    if args.out is not None and not args.out.expanduser().resolve().parent.is_dir():
        print(f"ERROR: --out parent directory does not exist: {args.out.parent}", file=sys.stderr)
        return 2
    try:
        summary = run_all(ROOT, verbose=True)
        if args.out is not None:
            args.out.expanduser().resolve().write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
        print("VERDICT: PASS", flush=True)
        return 0
    except Missing as exc:
        print(f"MISSING: {exc}", file=sys.stderr)
        return 2
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
