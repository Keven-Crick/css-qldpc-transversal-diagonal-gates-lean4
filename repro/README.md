# Distance-Shortening Collapse, Local Isolation Bounds, and Pauli-Only No-Go Theorems for Transversal Diagonal Gates on CSS and qLDPC Codes in Pure-Init Lean 4

Keven Crick · Version 1.0.0 · 2026-12-30 · Apache-2.0  
Version DOI: [10.5281/zenodo.25774545](https://doi.org/10.5281/zenodo.25774545) · Concept DOI: [10.5281/zenodo.25774544](https://doi.org/10.5281/zenodo.25774544)

## Reproduction guide

The single-block model uses a product of single-qubit Z rotations preserving the full CSS codespace. Exponent p means angles on the grid pi / 2^p. All upper bounds below assume preservation. See [the paper](../latex/main.pdf) for proofs and [the theorem map](../README.md) for Lean identifiers.

## Contribution Classification and Compounding Leverage

Following a four-category contribution classification (*Original Discovery*, *Formalization*, *Independent Verification*, *Rediscovery + Extension*), with a dated bounded public literature check on `2026-12-30 UTC` (arXiv Atom XML API and primary PDFs, Crossref API, DataCite API, Zenodo API, and GitHub repositories; paywalled venues and unindexed preprints were not exhaustively audited):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Theorem 1b: Local isolation-degree dominance and blocklength-independent qLDPC check-weight bound `p <= w_X - 2` (`exists_isolation_of_support_span`, `exists_isolation_le_wt_sub_one`, `dyadic_of_qldpc_check_weight`) | **Original Discovery**, **Formalization** | For each j choose x in C2 with x_j = 1 and wt(x) <= w_X. Under `C1.DualDistGe 3` (`d(C1^perp) >= 3`), proves `r_j <= dim(C1|_{supp x}) - 1 <= min(k1 - 1, wt(x) - 1)` and blocklength-independent `p <= w_X - 2` for `w_X >= 2`. Complementary to Aikio (`github.com/nj-aikio/css-check-weight-thresholds`, Lean 4.28, exact check-weight thresholds under `d_Z >= 4`). Note: no weakly self-dual `p <= w_X - 3` refinement is mechanized in Lean. |
| Theorems 2a and 2b: Distance shortening and merging | **Original Discovery**, **Formalization** | For finite d with `d(C2^perp) >= d >= 3`, `d - 3 <= n - 1`, `k2 >= d - 1`, shorten away from j and sum over messages of the shortened code, including repetitions: physical `p <= k2 - d + 1`. With `d_Z >= 3, k2 >= 2`, merging gives an exact representative and original logical phases at `p <= k2 - 2`, not necessarily a physical bound on the input. This addresses Reddy and Kashyap (arXiv:2612.42545v1, Sec. VIII) with sharper sufficient bounds, sharp families and an exact physical lattice test (3a), not an optimal representative algorithm for all degenerate pairs. |
| Theorem 4: Pauli and Clifford restrictions | **Original Discovery**, **Formalization** | For each j choose x in C2 and u in C1. If their intersection is exactly j, then physical `p = 0` without distance assumptions. If it contains j and has weight at most two, and `d(C1^perp) >= 3`, then physical `p <= 1`. |
| Theorem 5b: Infinite `d_Z = 3` punctured QRM sharpness `[[2^m - 1, 1, 3]]` for all `m >= 3` (`qrmCode_sharp_exact`) | **Original Discovery**, **Formalization** | Proves both physical upper bound `p <= m - 2 = k2 - 2` and failure of both physical and logical grids at `m - 3` via uniform `alpha_U = 1 / 2^{m - 1}` for every `m >= 3` (Steane `m = 3`, QRM(4) `m = 4`, QRM(5) `m = 5`, ...). Lean proves `DZGe 3`; `d_Z <= 3` and basis full rank are checked for m = 3, 4, 5 in `verify_all.py`. |
| Theorem 6: Parametric 2D Toric (`L >= 3`), canonical IBM BB (`ell >= 4, m >= 4`), all 5 Table 1 IBM BB codes (`p = 0`), and exact Binary Golay `[[23, 1, 7]]` (`p = 1`) (`toric_stars_pauli_only`, `bb_pauli_only_of_origin_shifts`, `ibmBB_canonical_pauli_only`, `golayCode_exact_p1`) | **Original Discovery**, **Formalization** | Certifies `p = 0` on all 5 Bravyi et al. (*Nature* 2024, Table 1 / Table 3) IBM BB codes (`702` total qubits) and exact `p = 1` (both upper bound via cyclic 3-way isolation and physical/logical lower bound via uniform `S`) on Binary Golay `[[23, 1, 7]]`. Explicit nuances: `ibmBB_canonical_pauli_only` covers all `ell >= 4, m >= 4`, including `k = 0` pairs like `(4, 4)` (`[[32, 0]]`) and `(5, 5)` (`[[50, 0]]`); weight-8 self-dual BB codes (Liang and Chen `2510.05211v2`) avoid overlap-1 and admit transversal `S` inside the model (`p >= 1`); fold-transversal gates (Eberhardt and Steffan, IEEE TIT 2025) and restricted-subspace qLDPC gates (Yiming Li et al. `2612.39619v1` Sec. 2.1) lie outside the single-block single-qubit model. |
| Theorem 1a (`andFold_inLattice`, `dyadic_at_of_isolation`) | **Formalization**, **Rediscovery + Extension** | Extends Camps-Moreno, López, Matthews, Rengaswamy, and San-José (`arXiv:2601.21514v2`, Theorem III.2, mod `N = 2^l`) to exact `Z^n` lattice membership `2^r * (u_0 & ... & u_{r-1} & x) in Lambda(C1, C2)` over arbitrary `PhaseGrp G` (additive abelian group with a specified injective integer homomorphism, including `Q`, `R`, `C`). |
| Theorem 3a (`int_subgroup_duality`, `exact_dyadic_lattice_duality`) | **Independent Formalization + CSS Specialization** | Independent pure-`Init` rational separation proof using classical logic (reverse implication for general subgroups), with a CSS equivalence over `QVal` for dyadic tests `2^m e_j in Lambda(C1, C2)`, crediting Ehara and Haruna (`arXiv:2612.16341v1`, Theorem 1 and Lemmas S2-S3) for general quantum-code integer-lattice Pontryagin duality. |
| Theorem 3b (`exact_uniform_rotation_divisibility`) and Theorem 5a / RK Theorem 3 (`rmCode_sharp_exact`, `dyadic_of_dZ_ge_2_RK`) | **Formalization** | Mechanizes Camps-Moreno et al. (`arXiv:2601.21514v2`, Corollary III.5 and Examples III.6/III.8/III.16) and Reddy and Kashyap (`arXiv:2612.42545v1`, Theorem 3, who already refuted and repaired Anderson and Jochym-O'Connor 2016 Theorem 1; see Sec. III and Example 3). |
| Dual-ISA + `leanexport` / Rust `nanoda 0.4.31` kernel verification (`lean_verification_receipt.json`, `verify.py`) | **Independent Verification** | Settled Dual-ISA (`x86_64` + `aarch64`) pre-scrub `leanchecker --fresh Audit` replay plus `x86_64` post-comment-scrub byte-identical `leanexport` equivalence (`550,587` lines) and independent Rust `nanoda 0.4.31` kernel check (`4,053` declarations, `0` typechecker errors). |

**Compounding Leverage:** Reuse `BinCode` for Walsh orthogonality and shortening, `PhaseLattice` for exact integer constraints and merging, and `DistanceShortening` for rational separation without Smith normal form. In `QECBenchmarks` the BB lemma fixes three axis-patterned displacement slots per half with Boolean OR. It does not implement arbitrary polynomials or binary cancellation of duplicate slots.

## Key Verified Benchmarks (`p_RK` vs. `p_short` vs. `p_EXACT`)

| Code | Parameters | `k1` | `k2` | `d(C2^perp)` | `p_RK = k1 - 2` | `p_short = k2 - d + 1` | `p_EXACT` | Witness / Certification |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `rmCode(2)` | `[[4, 2, 2]]` | `3` | `1` | `2` | `1` | -- | `1` | Alternating `+-1/4` (`CZ`) |
| `rmCode(3)` 3D Color | `[[8, 3, 2]]` | `4` | `1` | `2` | `2` | -- | `2` | Alternating `+-1/8` (`CCZ`) |
| `rmCode(4)` | `[[16, 4, 2]]` | `5` | `1` | `2` | `3` | -- | `3` | Alternating `+-1/16` (`CCCZ`) |
| `qrmCode(3)` Steane | `[[7, 1, 3]]` | `4` | `3` | `3` | `2` | `1` | `1` | Uniform `1/4` (`S^dagger`) |
| `qrmCode(4)` QRM(4) | `[[15, 1, 3]]` | `5` | `4` | `3` | `3` | `2` | `2` | Uniform `1/8` (`T^dagger`) |
| `qrmCode(5)` QRM(5) | `[[31, 1, 3]]` | `6` | `5` | `3` | `4` | `3` | `3` | Uniform `1/16` (`sqrt(T)^dagger`) |
| `RM(2,4)/RM(1,4)` | `[[16, 6, 4]]` | `11` | `5` | `4` | `9` | `2` | `1` | HNF + uniform `S` |
| Hamming CSS | `[[15, 7, 3]]` | `11` | `4` | `3` | `9` | `2` | `1` | HNF + uniform `S` |
| Binary Golay | `[[23, 1, 7]]` | `12` | `11` | `7` | `10` | `5` | `1` | Cyclic 3-way isolation + uniform `S` |
| 2D Toric (`L >= 3`) | `[[2L^2, 2, L]]` | `L^2 + 1` | `L^2 - 1` | `min(4, L)` | `L^2 - 1` | -- | `0` | Adjacent-star overlap-1 (Pauli only) |
| IBM BB `[[72, 12, 6]]` | `(ell, m) = (6, 6)` | `42` | `30` | `6` | `40` | -- | `0` | All `72` qubits overlap-1 |
| IBM BB `[[90, 8, 10]]` | `(ell, m) = (15, 3)` | `49` | `41` | `6` | `47` | -- | `0` | All `90` qubits overlap-1 |
| IBM BB `[[108, 8, 10]]` | `(ell, m) = (9, 6)` | `58` | `50` | `6` | `56` | -- | `0` | All `108` qubits overlap-1 |
| IBM Gross `[[144, 12, 12]]` | `(ell, m) = (12, 6)` | `78` | `66` | `6` | `76` | -- | `0` | All `144` qubits overlap-1 |
| IBM Two-Gross `[[288, 12, 18]]` | `(ell, m) = (12, 12)` | `150` | `138` | `6` | `148` | -- | `0` | All `288` qubits overlap-1 |

The third entry of a quantum label is not the classical shortening input. Dashes mean not plotted or used. For standard toric stars the kernel is the cycle space: shortest winding loops have length L and shortest contractible cycles have length four. For the five standard IBM matrices, the weight-six Z checks lie in C1^perp and hence in C2^perp. To verify the reverse bound, form the columns of H_X from Table 2 of the paper. In each case the columns are distinct and nonzero; XORs of unordered pairs of distinct columns are distinct and disjoint from the columns and from all XORs of triples of distinct columns. This rules out dependencies of sizes one through five. These classical distances are external calculations, not assumptions of the singleton proof or claims about arbitrary superspaces.

## Lean 4.37.0 Verification and Provenance

- **Pure-`Init` zero-dependency build:** `lean/lean-toolchain` pins `leanprover/lean4:v4.37.0`, `lean/lake-manifest.json` has `"packages": []`, zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `by decide`, zero `unsafe`, zero `partial`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Complete inventory:** `156` public theorems (`100%` audited in `lean/Audit.lean`), `16` private theorems (`172` total theorems), `61` public definitions/structures/inductives, and `1` private definition = **`234` total named declarations** across `6` library modules (`BinCode`, `PhaseLattice`, `IsolationBounds`, `DistanceShortening`, `SharpnessFamilies`, `QECBenchmarks`), root `CSSDyadicGates.lean`, and `Audit.lean`.
- **Dual-ISA pre-scrub settlement:** Independent `x86_64` and `aarch64` replays verified the pre-scrub reference archive (`23f65ba6...`) with `lake --wfail build CSSDyadicGates Audit`, `lake env leanchecker -v CSSDyadicGates`, and `lake env leanchecker -v --fresh Audit`, producing byte-identical cross-architecture digest `f1baf953...` (`156/156` public theorems, `0` non-standard axioms, `22/22` fail-closed negative controls).
- **Comment-only public hygiene provenance (`source_edits.json`, explicitly qualified `x86_64`-only post-scrub check):** Zero Lean code, definition, theorem statement, proof, import, or option lines were altered (`edited_lean_code_lines = 0`). Strictly `47` comment lines across `6` `.lean` files were updated for public release (removing pre-publication internal tags, fixing Reddy-Kashyap locators to Lemma 15 eq. (7) / Theorem 3 / Remark 2, crediting Camps-Moreno et al. and Ehara-Haruna, removing the unmechanized weakly self-dual `p <= w_X - 3` comment from `IsolationBounds.lean`, aligning docstring identifiers, clarifying injective `Z -> G` on `PhaseGrp`, and disclosing `k = 0` pairs in `ibmBB_canonical_pauli_only`). On `x86_64`, `leanexport` dumps of all `156` public theorems before and after those `47` comment edits are `100%` byte-for-byte identical (`27,623,649` bytes, `550,587` lines, SHA-256 `f89429f3...`), the `156`-theorem axiom digest is byte-identical (`88707b66...`), and the independent Rust kernel `nanoda 0.4.31` verified all `4,053` exported declarations with `0` typechecker errors using only `{Classical.choice, Quot.sound, propext}`. Full `verify.py --with-lean` additionally verified the exact read-only files of `lean/` on `x86_64`.

## Explicit Scope Disclosures

1. **Additive phase-preservation boundary:** All Lean theorems formalize directly from `CSSCode.Preserves` (Reddy and Kashyap `arXiv:2612.42545v1`, Lemma 15, eq. (7)) for single-block single-qubit physical `Z`-rotations rather than re-formalizing `2^n x 2^n` complex unitaries or Reddy-Kashyap Theorems 1-2.
2. **Two grids:** Under the hypotheses of 2a above, `IsDyadic` applies to the input. In 2b, `d_Z >= 3, k2 >= 2` imply an alpha-prime with `SameLogicalAction` (equal dot products before reduction) and `IsDyadic` at k2 - 2, plus `LogicalPhaseDyadic` at k2 - 2 for alpha. Zero-padded Steane and Reddy–Kashyap Example 3 show why these are different.
3. **No unmechanized weakly self-dual refinement:** No weakly self-dual `p <= w_X - 3` theorem is mechanized anywhere in `CSSDyadicGates`.
4. **Canonical BB `k = 0` pairs and weight-8 BB contrast:** `ibmBB_canonical_pauli_only` quantifies over all `ell >= 4, m >= 4`, which includes `k = 0` sizes `(4, 4)` (`[[32, 0]]`) and `(5, 5)` (`[[50, 0]]`) alongside `k > 0` IBM BB codes; weight-8 self-dual BB codes (Liang and Chen `2510.05211v2`) avoid overlap-1 and admit transversal `S`.
5. **External facts:** `PhaseGrp G` specifies an additive abelian group with an injective integer homomorphism; torsion elsewhere is allowed. Lean proves `DZGe 2` for `rmCode` and `DZGe 3` for `qrmCode`. Rank and reverse distance inequalities are proved on paper and checked numerically only for m = 2, 3, 4 and m = 3, 4, 5 respectively. The bundled Lake package metadata is 0.1.0, distinct from release 1.0.0.

## Repository Layout

- `lean/` - Pure-`Init` Lean `4.37.0` package (`CSSDyadicGates`, `11` files).
- `lean_mutants.json` — 12 paired accepted proofs / rejected altered proof attempts (M01–M12) and eight source edits (S01–S08). Read the interpretation below before using the legacy labels.
- `lean_verification_receipt.json` - Complete Dual-ISA pre-scrub receipts plus explicitly qualified `x86_64`-only post-comment-scrub `leanexport`, `nanoda 0.4.31`, and `verify.py --with-lean` receipts, including the full `156`-theorem axiom table.
- `expected_output.json` - Deterministic zero-float integer and rational targets for all Python `GF(2)`, HNF lattice, IBM BB, Golay, QRM, Toric, and scope-counterexample cross-checks.
- `source_edits.json` - Exact file-by-file and comment-line provenance with `sha256_without_comments` invariants.
- `verify_all.py` — Python 3.11+ standard library, offline verification of integrity, Lean inventory, provenance and exact arithmetic. The 4 + 9 + 7 + 12 = 32/32 controls comprise four manifest cases (one missing, three corrupt/stray/malformed), nine Lean hygiene, audit and provenance cases, seven receipt, mutant-anchor and expected-output cases, and twelve QEC/HNF/BB/Golay checker cases (N1–N12; N12 also exercises five scanner rules).
- `verify.py` - Full read-only offline verifier with `--with-lean`, adding live Lean `4.37.0` build (`-DElab.async=false`, `lake --wfail build CSSDyadicGates Audit`), `156/156` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` refusals, and all `12` paired proofs + `20` mutants.
- `ATTRIBUTION.md` - Complete prior-art citations, companion DOIs, and license disclosures.
- `LICENSE` - Apache License, Version 2.0.
- `SHA256SUMS` - SHA-256 checksum manifest for all files except itself in this directory.

### What the rejection counts mean

The recorded x86_64 replay accepted 12/12 paired proofs and rejected 20/20 altered attempts and source mutants. In particular, M01/M03/M04/M08/M09 fail guards under the reused proof script. The legacy `false_because` field in the archived input is not a disproof; the following qualifications supersede its explanations for these cases:

- M01: With k2 = 1 and d_Z >= 3, zero and equal C2 columns force the same relations on C1, hence C1 = C2. Concentrate the integral sum on one active site, or take zero if none is active. The exponent-zero representative exists.
- M03: At length 23 and dual distance at least seven even the six-row control is conditional on impossible data. The 277 weight-at-most-two syndromes must be distinct, exceeding 64; five rows cannot work either.
- M04: The reused proof needs 2 <= w_X. Unit checks force integral angles in turns, so the natural-number-truncated exponent zero actually works.
- M08/M09: Reducing a cube to one does not merge the three monomials. For sizes (3,6) and (6,3), respectively, use left/right shifts (0,2)/(1,0) and (0,1)/(2,0). Each isolates left (0,2) and right (2,0); their translates cover all 36 sites. The fixed proof requires both periods at least four.
- S05 weakens the integrality test on the right of 3a; S06 strengthens the intersection test on the right of 3b. Not all edits are strengthenings.

## Verification Commands

Run the relative commands from this reproduction directory, or use absolute script paths from elsewhere, e.g. `python3 -I -B /path/to/repro/verify_all.py` from `/`. The tree may be read-only (0555/0444). Use a writable temporary directory and put any optional output outside the tree. Python 3.11+ is required.

```bash
# 1. Fast pure-stdlib verification (no Lean toolchain required)
python3 -I -B verify_all.py

# 2. Full verification including Lean 4.37.0 build, --fresh leanchecker, and all 20 mutants
python3 -I -B verify.py --with-lean

# 3. Full verification with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 4. Write deterministic JSON summary of full Lean verification
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /path/to/output/summary.json
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unknown CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `ATTRIBUTION.md` for prior-art citations and companion release DOIs. No GitHub Actions workflows are included.
