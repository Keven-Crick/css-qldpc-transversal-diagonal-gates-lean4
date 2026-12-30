# Attribution, Prior Art, and License Disclosures

Copyright (c) 2026 Keven Crick. All code, Lean 4 proof modules, verification scripts, and documentation in this repository are released under the **Apache License, Version 2.0** (`LICENSE`). No third-party code or Lean dependencies (`lake-manifest.json` has `"packages": []`) are bundled in this repository.

## Primary Problem Source and Direct Theorem-Level Prior Art

1. **K. Sai Mineesh Reddy and Navin Kashyap (2026), *Physical Z-Rotations Suffice to Transversally Realize Logical Diagonal Gates in CSS Codes*, `arXiv:2612.42545v1` (26 Dec 2026):**
   - **Theorems 1-2:** prove that physical single-qubit `Z`-rotations suffice for any single-block transversally realizable logical diagonal gate in a CSS code.
   - **Lemma 15 (eq. (7), p. 11; proof App. B, p. 16):** establishes the additive phase-preservation criterion `alpha . (u xor x) - alpha . u in Z` for all `u in C1, x in C2`, formalized directly as `CSSCode.Preserves`.
   - **Theorem 3 (p. 6) and Section III / Example 3 (p. 13):** prove `p <= k1 - 2` for `d_Z >= 2` (formalized in `DistanceShortening.lean` as `dyadic_of_dZ_ge_2_RK`), refute Anderson and Jochym-O'Connor (2016) Theorem 1 via `[[21, 1, 3]]` concatenated Steane with `R_Z(pi/6)^{otimes 21}`, and repair it under `d(C1^perp) >= 3`.
   - **Remark 2 (p. 12):** bounds logical diagonal phases by `theta . y in (pi / 2^{k2 - 1}) Z` (`p <= k2 - 1`).
   - **Section VIII (Conclusion, p. 13):** poses the explicit open problem of determining the smallest sufficient dyadic exponent `p` from the structure of `(C1, C2)`, which our Theorems 1b, 2a-2b, 4, 5b, and 6 directly address.
   - Companion paper: **K. Sai Mineesh Reddy and Navin Kashyap (2026)**, *Realizing Logical Diagonal Gates via Transversal Physical Z-Rotations in CSS Codes*, `arXiv:2608.19094v5` (rev. 2 Oct 2026).

2. **Eduardo Camps-Moreno, Hiram H. Lopez, Gretchen L. Matthews, Narayanan Rengaswamy, and Rodrigo San-Jose (2026), *Transversal gates for quantum CSS codes*, `arXiv:2601.21514v2` (29 Jan 2026, rev. 31 Oct 2026):**
   - **Theorem III.2 (pp. 5-6):** proves iterated 2-adic Schur-product closure mod `N = 2^l` via `v + w = v xor w - 2(v & w)`. Our `IsolationBounds.andFold_inLattice` extends this induction to exact integer-lattice membership `2^r (u_0 & ... & u_{r-1} & x) in Lambda(C1, C2)` over arbitrary `PhaseGrp G`.
   - **Corollary III.5 (p. 7):** establishes the exact uniform-rotation divisibility criterion `(1,...,1) in H_N iff N | wt(v)` and `(N/2) | wt(v & w)` for all `v in C2, w in C1`, mechanized verbatim in `DistanceShortening.exact_uniform_rotation_divisibility` (Theorem 3b).
   - **Examples III.6, III.8, III.16 and Theorem III.7 (pp. 7-8, 12):** analyze `C2 = RM(0, m), C1 = RM(1, m)` (`rmCode m`, including `CCZ` on `[[8, 3, 2]]`), mechanized in `SharpnessFamilies.rmCode_sharp_exact` (Theorem 5a).

3. **Koki Ehara and Junichi Haruna (2026), *Structure theorem and angle bound for transversal gates of quantum codes*, `arXiv:2612.16341v1` (10 Dec 2026):**
   - **Theorem 1 (p. 2) and Supplemental Material Lemmas S2-S3 (pp. 8-9):** establish general integer-lattice Pontryagin duality `L / I = Q_conn^perp / Q_supp^perp = Hom(Q_supp / Q_conn, U(1))` for arbitrary quantum codes via Smith normal form. Our `DistanceShortening.int_subgroup_duality` and `exact_dyadic_lattice_duality` (Theorem 3a) provide an independent constructive pure-`Init` Lean 4 proof over `QVal` specialized to CSS coordinate-wise 2-adic exponents `2^m e_j in Lambda(C1, C2)`.
   - **Theorem 3:** proves a total rotation-angle lower bound `W(theta) >= d_diag / 2`.

4. **Antton Aikio (2026), *Check-Weight Thresholds for Transversal Diagonal Gates in CSS Codes*, GitHub `nj-aikio/css-check-weight-thresholds` (Nov 2026):**
   - Lean `4.28.0` formalization (`1,356` theorems) establishing exact check-weight thresholds under `d_Z >= 4` (`w_X <= 5 => Pauli`, `w_X <= 11 => Clifford`, uniform `S/T => w_X >= 8, 16`), complementary to our general `d(C1^perp) >= 3` bound `p <= w_X - 2` and overlap-1 Pauli-only theorems.

## Contemporary 2025-2026 CSS Transversal Diagonal Gate and qLDPC Literature

5. **Junichi Haruna (2026)**, *Homological Origin of the Transversal Implementability of Logical Diagonal Gates in Quantum CSS Codes*, Prog. Theor. Exp. Phys. 2026(8):083A03 (`doi:10.1093/ptep/ptag133`, preprint `arXiv:2602.14499v3`, companion tool `github.com/junichiharuna/bockstein-gate-check`).
6. **Koki Ehara and Junichi Haruna (2026)**, *Homological classification of logical diagonal gates in the Clifford hierarchy*, `arXiv:2611.39364v2` (rev. 16 Dec 2026; Proposition 7 constructs depth-1/2 intra-block two-qubit `CZ` on the 2D Toric code, contrasting with our single-qubit `p = 0` no-go).
7. **Andreas Bauer (2026)**, *Finding diagonal logical gates in CSS codes and circuits*, `arXiv:2607.26477v1` (29 Jul 2026; `O(n^3)` 2-group pullback-kernel finder `github.com/andibau13/diagonal-gate-finder` on finite CSS codes including Toric and BB instances).
8. **Xi He, Chao Zhang, Shilin Huang, and Bei Zeng (2026)**, *Finite Classification of Transversal Diagonal Gates Beyond Stabilizer Codes*, `arXiv:2610.29955v1` (21 Oct 2026; Lean 4 finite physical-order bounds and SSLP classification at `github.com/xh-xihe/sslp-classification`).
9. **Shiroman Prakash (2026)**, *A Singleton bound for codes with transversal non-Clifford gates, and a Tsfasman-Vladut-Zink construction for large alphabets*, `arXiv:2612.00424v1` (30 Nov 2026).
10. **Eric J. Kuehnke and Jens Eisert (2026)**, *Optimality of CSS codes with transversal non-Clifford gates under full logical action*, `arXiv:2612.16818v1` (10 Dec 2026).
11. **Jose Alberto Guzman-Vega, Juan Carlos Jimenez-Cervantes, and Eliseo Sarmiento-Rosales (2026)**, *Schur saturation and the Clifford ceiling in qudit CSS codes*, `arXiv:2611.31953v1` (24 Nov 2026).
12. **Yiming Li, Zimu Li, Zhengyi Han, Han Zheng, and Zi-Wen Liu (2026)**, *Addressable T Gates on Good Quantum LDPC Codes via p-adic Chern-Simons Theory*, `arXiv:2612.39619v1` (23 Dec 2026; Section 2.1 operates on a restricted logical subspace with complementary logicals fixed in `|0>`, distinct from full-codespace single-block preservation).
13. **Zijian Liang and Yu-An Chen (2026)**, *Self-dual bivariate bicycle codes with transversal Clifford gates*, `arXiv:2510.05211v2` (rev. 11 Jan 2026; weight-8 self-dual BB codes admitting transversal `S` and `H`, contrasting with weight-6 IBM BB codes certified `p = 0`).
14. **Jens Niklas Eberhardt and Vincent Steffan (2025)**, *Logical Operators and Fold-Transversal Gates of Bivariate Bicycle Codes*, IEEE Trans. Inf. Theory 71(2):1140-1152 (`doi:10.1109/TIT.2024.3521638`, preprint `arXiv:2407.03973v1`).
15. **Esther Xiaozhen Fu, Han Zheng, Zimu Li, and Zi-Wen Liu (2025)**, *No-go theorems for logical gates on product quantum codes*, `arXiv:2507.16797v2` (rev. 16 Oct 2025).

## Foundational QEC, CSS, Bivariate Bicycle, and Formal Verification Literature

16. **Sergey Bravyi, Andrew W. Cross, Jay M. Gambetta, Dmitri Maslov, Patrick Rall, and Theodore J. Yoder (2024)**, *High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627(8005):778-782 (`doi:10.1038/s41586-024-07107-7`, preprint `arXiv:2308.07915v2`, Table 1 and Table 3 IBM Bivariate Bicycle polynomials).
17. **Jonas T. Anderson and Tomas Jochym-O'Connor (2016)**, *Classification of transversal gates in qubit stabilizer codes*, Quantum Inf. Comput. 16(9-10):771-802 (`doi:10.26421/QIC16.9-10-3`, preprint `arXiv:1409.8320v1`).
18. **Narayanan Rengaswamy, Robert Calderbank, Michael Newman, and Henry D. Pfister (2020)**, *On Optimality of CSS Codes for Transversal T*, IEEE J. Sel. Areas Inf. Theory 1(2):499-514 (`doi:10.1109/JSAIT.2020.3012914`, preprint `arXiv:1910.09333v3`).
19. **Jingzhen Hu, Qingzhong Liang, and Robert Calderbank**, *Designing the Quantum Channels Induced by Diagonal Gates*, Quantum 6:802 (2022, `doi:10.22331/q-2022-09-08-802`); *Divisible Codes for Quantum Computation*, `arXiv:2204.13176v1` (2022); *Climbing the diagonal Clifford hierarchy*, Academia Quantum 2(4) (2025, `doi:10.20935/acadquant7957`).
20. **Mark A. Webster, Armanda O. Quintavalle, and Stephen D. Bartlett (2023)**, *Transversal diagonal logical operators for stabiliser codes*, New J. Phys. 25(10):103018 (`doi:10.1088/1367-2630/acfc5f`, preprint `arXiv:2303.15615v2`).
21. **Jeongwan Haah (2018)**, *Towers of generalized divisible quantum codes*, Phys. Rev. A 97(4):042327 (`doi:10.1103/PhysRevA.97.042327`, preprint `arXiv:1709.08658v2`).
22. **Bryan Eastin and Emanuel Knill (2009)** (`doi:10.1103/PhysRevLett.102.110502`); **Sergey Bravyi and Robert Konig (2013)** (`doi:10.1103/PhysRevLett.110.170503`); **Tomas Jochym-O'Connor, Aleksander Kubica, and Theodore J. Yoder (2018)** (`doi:10.1103/PhysRevX.8.021047`); **Simon Burton and Dan Browne (2022)** (`doi:10.1109/TIT.2021.3131043`); **A. R. Calderbank and Peter W. Shor (1996)** (`doi:10.1103/PhysRevA.54.1098`); **Andrew Steane (1996)** (`doi:10.1098/rspa.1996.0136`).
23. **Leonardo de Moura and Sebastian Ullrich (2021)**, *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699:625-635 (`doi:10.1007/978-3-030-79876-5_37`); **Mario Carneiro (2024)**, *Lean4Lean: Verifying a Typechecker for Lean, in Lean*, `arXiv:2403.14064v3`; and the independent Rust kernel `nanoda` (`0.4.31`).

## Companion Pure-Init Lean 4 QEC Releases

- Keven Crick (2026), *Prime-Qudit and Binary 4-Block Strictly Non-LC-CSS qLDPC Codes: Pure Lean 4 Obstructions, Dual-ISA Exact Distance Certificates, and Code-Capacity / Circuit-Level BP+OSD Decoding*, Zenodo v1.1.1 (`doi:10.5281/zenodo.25449303`, Concept DOI `doi:10.5281/zenodo.25440582`).
- Keven Crick (2026), *Exact Selectors for the Distance-5 Rotated Surface Code: Line-Parity Recovery, Certified Correlated Lookup, and a Dual-ISA Lean 4 Replay*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25457922`, Concept DOI `doi:10.5281/zenodo.25457921`).
- Keven Crick (2026), *qec-weight8-twobatch: Two-Batch Adaptive Syndrome Scheduling for Seven Weight-8 Non-CSS qLDPC Codes in the Static Data-plus-Readout 2-Fault Model*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25451062`, Concept DOI `doi:10.5281/zenodo.25451061`).
