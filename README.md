# Distance-Shortening Collapse, Local Isolation Bounds, and Pauli-Only No-Go Theorems for Transversal Diagonal Gates on CSS and qLDPC Codes in Pure-Init Lean 4

Keven Crick · Version 1.0.0 · 2026-12-30 · Apache-2.0  
Version DOI: [10.5281/zenodo.25774545](https://doi.org/10.5281/zenodo.25774545) · Concept DOI: [10.5281/zenodo.25774544](https://doi.org/10.5281/zenodo.25774544)

[Paper](latex/main.pdf) · [Sources](latex/main.tex) · [Reproduction guide](repro/README.md) · [Repository](https://github.com/Keven-Crick/css-qldpc-transversal-diagonal-gates-lean4)

## Theorem-to-Lean citation map

Cite the version DOI, paper theorem and declaration below. Prefix every name with `CSSDyadicGates.` See [Audit.lean](repro/lean/Audit.lean) and Appendix A for the complete index.

| Paper | Source | Declaration within CSSDyadicGates |
|---|---|---|
| 1a | [IsolationBounds.lean](repro/lean/CSSDyadicGates/IsolationBounds.lean) | `CSSCode.andFold_inLattice`<br>`CSSCode.dyadic_at_of_isolation` |
| 1b | [IsolationBounds.lean](repro/lean/CSSDyadicGates/IsolationBounds.lean) | `CSSCode.exists_isolation_of_support_span`<br>`CSSCode.exists_isolation_le_wt_sub_one`<br>`CSSCode.dyadic_of_qldpc_check_weight` |
| 2a | [BinCode.lean](repro/lean/CSSDyadicGates/BinCode.lean) | `BinCode.exists_shortened_subcode` |
| 2a | [DistanceShortening.lean](repro/lean/CSSDyadicGates/DistanceShortening.lean) | `CSSCode.pow2_sub_one_unit_inLattice_of_subcode`<br>`CSSCode.dyadic_of_C2_dualDist`<br>`CSSCode.isDyadic_of_C2_dualDist` |
| 2b | [PhaseLattice.lean](repro/lean/CSSDyadicGates/PhaseLattice.lean) | `CSSCode.exists_merged_reduction` |
| 2b | [DistanceShortening.lean](repro/lean/CSSDyadicGates/DistanceShortening.lean) | `CSSCode.dyadic_collapse_of_dZ_ge_3` |
| RK comparison | [DistanceShortening.lean](repro/lean/CSSDyadicGates/DistanceShortening.lean) | `CSSCode.dyadic_of_dZ_ge_2_RK` |
| 3a | [DistanceShortening.lean](repro/lean/CSSDyadicGates/DistanceShortening.lean) | `int_subgroup_duality`<br>`CSSCode.exact_dyadic_lattice_duality` |
| 3b | [DistanceShortening.lean](repro/lean/CSSDyadicGates/DistanceShortening.lean) | `CSSCode.exact_uniform_rotation_divisibility` |
| 4(i), 4(ii) | [IsolationBounds.lean](repro/lean/CSSDyadicGates/IsolationBounds.lean) | `CSSCode.pauli_only_of_overlap_one`<br>`CSSCode.clifford_only_of_overlap_two` |
| 5a | [SharpnessFamilies.lean](repro/lean/CSSDyadicGates/SharpnessFamilies.lean) | `rmCode_dZ_ge_2`<br>`rmCode_sharp_exact` |
| 5b | [SharpnessFamilies.lean](repro/lean/CSSDyadicGates/SharpnessFamilies.lean) | `qrmCode_C2_dualDistGe3`<br>`qrmCode_dZ_ge_3`<br>`qrmCode_sharp_exact` |
| 6(i) | [SharpnessFamilies.lean](repro/lean/CSSDyadicGates/SharpnessFamilies.lean) | `toric_stars_pauli_only` |
| 6(ii) | [QECBenchmarks.lean](repro/lean/CSSDyadicGates/QECBenchmarks.lean) | `bb_pauli_only_of_origin_shifts`<br>`ibmBB_canonical_pauli_only` |
| 6(ii), IBM | [QECBenchmarks.lean](repro/lean/CSSDyadicGates/QECBenchmarks.lean) | `ibmBB72_pauli_only`<br>`ibmBB90_pauli_only`<br>`ibmBB108_pauli_only`<br>`ibmBB144_gross_pauli_only`<br>`ibmBB288_two_gross_pauli_only` |
| 6(iii) | [QECBenchmarks.lean](repro/lean/CSSDyadicGates/QECBenchmarks.lean) | `golayCode_exact_p1` |
| Finite cases | [QECBenchmarks.lean](repro/lean/CSSDyadicGates/QECBenchmarks.lean) | `steane7_exact_p1`<br>`color8_exact_p2`<br>`qrm15_exact_p2`<br>`qrm31_exact_p3`<br>`toric18_pauli_only` |

## What the bounds say

A product of single-qubit Z rotations preserves a full CSS codespace. How fine must the angles be? Exponent p means a grid of pi / 2^p. For nested codes C2 in C1, write ki for the dimension of Ci.

- **Physical angles (2a).** With `d(C2^perp) >= d >= 3`, `d - 3 <= n - 1` and `k2 >= d - 1`, every preserving vector satisfies `p <= k2 - d + 1`.
- **Equivalent vector (2b).** With `d_Z >= 3` and `k2 >= 2`, an exact representative and the original logical phases satisfy `p <= k2 - 2`. The input can have non-dyadic angles. Punctured quantum Reed–Muller codes attain the bound physically and logically.
- **Local overlaps (4, 6).** If every qubit is the singleton intersection of a C2 word with a C1 word, the physical exponent is zero. This covers toric stars for L >= 3 and five IBM bicycle codes (702 positions). Liang–Chen weight-eight self-dual bicycle codes admit transversal S inside the model and escape the singleton hypothesis.

## Contributions and Compounding Leverage

The paper identifies the specific isolation and shortening bounds and their applications as **Original Discovery** within a non-exhaustive survey dated 2026-12-30, not a priority claim. **Formalization** also covers known results of Reddy and Kashyap and Camps-Moreno et al. The integer-lattice form of Schur closure is **Rediscovery + Extension**. **Independent Verification** includes kernel checks and finite arithmetic reconstructions. The binary shortening, lattice separation and translated-intersection lemmas can be reused independently. See Table 1 and [attribution](repro/ATTRIBUTION.md) for scope and prior art.

## Verify from the repository root

```bash
# Check all files, then run the Python 3.11+ standard-library checks
sha256sum --strict -c SHA256SUMS
python3 -I -B repro/verify_all.py

# Also rebuild and check the proofs with Lean 4.37.0 installed
python3 -I -B repro/verify.py --with-lean
```

The offline controls are **4 + 9 + 7 + 12 = 32/32** (manifest; source, audit and provenance; receipts and targets; mathematical checkers). Exit codes: `0` pass, `1` mismatch or failed check, `2` missing input, invalid invocation or unavailable required toolchain.

Six pure-`Init` modules contain **156 public + 16 private theorems**, 61 public and one private non-theorem declarations: **234 named declarations**. The bundled Lake package version 0.1.0 is distinct from this release. Dual-ISA pre-scrub checks ran on `x86_64` and `aarch64`. After 47 comment-only edits the `x86_64` replay compared byte-identical `leanexport` output (27,623,649 bytes; 550,587 lines); Rust `nanoda 0.4.31` checked 4,053 declarations with zero errors. The [receipt](repro/lean_verification_receipt.json) records **12/12 paired accepted proofs** and **20/20 rejected altered proof attempts and source mutants**. A rejected proof does not disprove a statement; see the reproduction guide for the five guard cases.

## Citation and license

See [CITATION.cff](CITATION.cff) and [Apache-2.0](LICENSE). Copyright 2026 Keven Crick, Independent Researcher · [ORCID](https://orcid.org/0009-0005-1705-5205) · kevencrick@icloud.com.
