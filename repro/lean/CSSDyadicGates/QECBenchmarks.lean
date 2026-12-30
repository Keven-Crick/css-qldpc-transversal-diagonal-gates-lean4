import CSSDyadicGates.SharpnessFamilies

/-!
# Certified QEC & qLDPC Benchmark Theorems (`QECBenchmarks`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats, zero `decide` / `native_decide`).

Proves **Theorem 6** — concrete certified kernel theorems on standard QEC and qLDPC
codes of fault-tolerant quantum computing, demonstrating dramatic collapses over Reddy–Kashyap's
`p_RK = k_1 - 2` (`arXiv:2612.42545v1`):

1. **General Translation-Invariant Bivariate Bicycle qLDPC Theorem (`bb_pauli_only_of_origin_shifts`):**
   For ANY Bivariate Bicycle CSS code on `2 ℓ m` qubits (`H_X = [A | B]` over `𝔽_2[x,y]/(x^ℓ-1, y^m-1)`),
   if two origin-row intersections isolate one `L`-qubit and one `R`-qubit, then EVERY preserving
   transversal `Z`-rotation satisfies `IsDyadic P 0 α` (`p = 0`, **Pauli `Z` ONLY**).
2. **Infinite Canonical IBM Bivariate Bicycle Family (`ibmBB_canonical_pauli_only`, `∀ ℓ ≥ 4, m ≥ 4`):**
   For `A = x^3 + y + y^2`, `B = y^3 + x + x^2` and **ALL `ℓ ≥ 4, m ≥ 4`**, EVERY preserving `α` is
   Pauli-only (`IsDyadic P 0 α`) — instantaneously certifying:
   - **IBM `[[72, 12, 6]]`** (`ℓ = 6, m = 6`: `p_RK = 40 → p = 0`),
   - **IBM `[[108, 8, 10]]`** (`ℓ = 9, m = 6`: `p_RK = 56 → p = 0`),
   - **IBM Gross `[[144, 12, 12]]`** (`ℓ = 12, m = 6`: `p_RK = 76 → p = 0`)!
3. **IBM `[[90, 8, 10]]` (`ibmBB90_pauli_only`, `p_RK = 47 → p = 0`) &
   IBM Two-Gross `[[288, 12, 18]]` (`ibmBB288_two_gross_pauli_only`, `p_RK = 148 → p = 0`):**
   All five flagship IBM Bivariate Bicycle codes from Bravyi et al. (*Nature* 2024) admit **ZERO**
   single-block non-Pauli transversal diagonal gates (`p = 0`)!
4. **Binary Golay `[[23, 1, 7]]` CSS Code (`golayCode_exact_p1`):**
   Proves **`p_EXACT(Golay [[23, 1, 7]]) = 1` EXACTLY** (both upper bound `IsDyadic P 1 α` via
   cyclic isolation `r_j ≤ 2`, lowering `p_RK = 10` and `p_short = 5` to exact `1`, AND exact
   physical + logical lower bound via uniform transversal `S = R_Z(π / 2)^{⊗ 23}` using Theorem 3b!).
5. **Exact Benchmark Instantiations of Sharpness Families:**
   - `[[4, 2, 2]]` (`p_EXACT = 1`),
   - `[[7, 1, 3]]` Steane (`p_RK = 2 → p_EXACT = 1`, Clifford `S`),
   - `[[8, 3, 2]]` 3D Color (`p_EXACT = 2`, transversal `CCZ`),
   - `[[15, 1, 3]]` QRM(4) (`p_RK = 3 → p_EXACT = 2`, transversal `T`),
   - `[[16, 4, 2]]` RM(1,4) (`p_EXACT = 3`, transversal `CCCZ`),
   - `[[31, 1, 3]]` QRM(5) (`p_RK = 4 → p_EXACT = 3`, transversal `√T`),
   - `[[18, 2, 3]]` 2D Toric `L = 3` (`p_RK = 8 → p = 0`, Pauli-only).
-/

namespace CSSDyadicGates

open CSSCode

/-! ## Section 1: General Bivariate Bicycle (BB) qLDPC Group-Algebra Engine -/
/-- `X`-stabilizer row `(r, c)` of a Bivariate Bicycle CSS code on `2 ℓ m` qubits with
`A = x^{a1} + y^{a2} + y^{a3}` and `B = y^{b1} + x^{b2} + x^{b3}` in `𝔽_2[x,y]/(x^ℓ-1, y^m-1)`.
Left block `L`: indices `a * m + b` (`0 ≤ a < ℓ, 0 ≤ b < m`);
Right block `R`: indices `ℓ * m + a * m + b`. -/
def bbRow (ell m a1 a2 a3 b1 b2 b3 r c : Nat) : BinVec (2 * (ell * m)) := fun e =>
  let L1 := ((r + a1) % ell) * m + (c % m)
  let L2 := (r % ell) * m + ((c + a2) % m)
  let L3 := (r % ell) * m + ((c + a3) % m)
  let R1 := ell * m + (r % ell) * m + ((c + b1) % m)
  let R2 := ell * m + ((r + b2) % ell) * m + (c % m)
  let R3 := ell * m + ((r + b3) % ell) * m + (c % m)
  (e.val == L1) || (e.val == L2) || (e.val == L3) ||
  (e.val == R1) || (e.val == R2) || (e.val == R3)

/-- Helper: cyclic translation on `2 ℓ m` BB qubits by `(dr, dc)` inside `ℤ_ℓ × ℤ_m`. -/
private def bbShiftCoord (ell m : Nat) (hm : 0 < m) (hell : 0 < ell) (dr dc : Nat) (e : Fin (2 * (ell * m))) :
    Fin (2 * (ell * m)) :=
  if h : e.val < ell * m then
    let a := e.val / m
    let b := e.val % m
    ⟨((a + dr) % ell) * m + ((b + dc) % m), by
      have ha : (a + dr) % ell < ell := Nat.mod_lt _ hell
      have hb : (b + dc) % m < m := Nat.mod_lt _ hm
      have hmul : ((a + dr) % ell + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hmul; omega⟩
  else
    let off := e.val - ell * m
    let a := off / m
    let b := off % m
    ⟨ell * m + ((a + dr) % ell) * m + ((b + dc) % m), by
      have ha : (a + dr) % ell < ell := Nat.mod_lt _ hell
      have hb : (b + dc) % m < m := Nat.mod_lt _ hm
      have hmul : ((a + dr) % ell + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hmul; omega⟩

private theorem bbShift_inv (ell m : Nat) (hm : 0 < m) (hell : 0 < ell) (dr dc : Nat)
    (e : Fin (2 * (ell * m))) :
    bbShiftCoord ell m hm hell (ell - dr % ell) (m - dc % m)
      (bbShiftCoord ell m hm hell dr dc e) = e := by
  have hmod_inv : ∀ (a d M : Nat), 0 < M → a < M → ((a + d) % M + (M - d % M)) % M = a := by
    intro a d M hM ha
    rw [Nat.mod_add_mod]
    have h1 : a + d + (M - d % M) = a + (d / M) * M + M := by
      have hdm := Nat.div_add_mod d M
      have hdlt : d % M < M := Nat.mod_lt d hM
      rw [Nat.mul_comm] at hdm; omega
    rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hlt_em : ∀ (a b : Nat), a < ell → b < m → a * m + b < ell * m := fun a b ha hb => by
    have hmul : (a + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.succ_mul] at hmul; omega
  have hdiv_mod : ∀ (a b : Nat), b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb => by
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  dsimp only [bbShiftCoord]
  by_cases h : e.val < ell * m
  · simp only [h, ↓reduceDIte]
    have ha : (e.val / m + dr) % ell < ell := Nat.mod_lt _ hell
    have hb : (e.val % m + dc) % m < m := Nat.mod_lt _ hm
    have h1 : ((e.val / m + dr) % ell) * m + ((e.val % m + dc) % m) < ell * m := hlt_em _ _ ha hb
    simp only [h1, ↓reduceDIte]
    apply Fin.ext; dsimp only
    rcases hdiv_mod _ _ hb with ⟨hd1, hm1⟩
    rw [hd1, hm1]
    have ha0 : e.val / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ h)
    have hb0 : e.val % m < m := Nat.mod_lt _ hm
    rw [hmod_inv _ _ _ hell ha0, hmod_inv _ _ _ hm hb0]
    have := Nat.div_add_mod e.val m; rw [Nat.mul_comm] at this; exact this
  · simp only [h, ↓reduceDIte]
    have ha : ((e.val - ell * m) / m + dr) % ell < ell := Nat.mod_lt _ hell
    have hb : ((e.val - ell * m) % m + dc) % m < m := Nat.mod_lt _ hm
    have hge : ¬ (ell * m + ((e.val - ell * m) / m + dr) % ell * m + ((e.val - ell * m) % m + dc) % m < ell * m) := by omega
    simp only [hge, ↓reduceDIte]
    apply Fin.ext; dsimp only
    have hsub : ell * m + ((e.val - ell * m) / m + dr) % ell * m + ((e.val - ell * m) % m + dc) % m - ell * m =
                ((e.val - ell * m) / m + dr) % ell * m + ((e.val - ell * m) % m + dc) % m := by omega
    rw [hsub]
    rcases hdiv_mod _ _ hb with ⟨hd1, hm1⟩
    rw [hd1, hm1]
    have hoff : e.val - ell * m < ell * m := by have := e.isLt; omega
    have ha0 : (e.val - ell * m) / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ hoff)
    have hb0 : (e.val - ell * m) % m < m := Nat.mod_lt _ hm
    rw [hmod_inv _ _ _ hell ha0, hmod_inv _ _ _ hm hb0]
    have := Nat.div_add_mod (e.val - ell * m) m; rw [Nat.mul_comm] at this; omega

private theorem bbRow_shift_equiv (ell m a1 a2 a3 b1 b2 b3 : Nat) (hm : 0 < m) (hell : 0 < ell)
    (r c dr dc : Nat) (e : Fin (2 * (ell * m))) :
    bbRow ell m a1 a2 a3 b1 b2 b3 (r + dr) (c + dc) (bbShiftCoord ell m hm hell dr dc e) =
    bbRow ell m a1 a2 a3 b1 b2 b3 r c e := by
  have hlt_em : ∀ (a b : Nat), a < ell → b < m → a * m + b < ell * m := fun a b ha hb => by
    have hmul : (a + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.succ_mul] at hmul; omega
  have hpair_eq : ∀ (x1 y1 x2 y2 : Nat), y1 < m → y2 < m →
      (x1 * m + y1 == x2 * m + y2) = ((x1 == x2) && (y1 == y2)) := fun x1 y1 x2 y2 hy1 hy2 => by
    cases h : (x1 * m + y1 == x2 * m + y2) with
    | true =>
      have heq := beq_iff_eq.mp h
      have hmod : (x1 * m + y1) % m = (x2 * m + y2) % m := congrArg (· % m) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at hmod
      have hx : x1 = x2 := Nat.eq_of_mul_eq_mul_right hm (by omega)
      rw [beq_iff_eq.mpr hx, beq_iff_eq.mpr hmod]; rfl
    | false =>
      symm; cases hx : (x1 == x2) with
      | false => rfl
      | true =>
        cases hy : (y1 == y2) with
        | false => rfl
        | true =>
          exfalso; rw [beq_iff_eq.mp hx, beq_iff_eq.mp hy] at h; simp at h
  have hshift_mod : ∀ (x y d M : Nat), 0 < M → x < M →
      (((x + d) % M == (y + d) % M)) = (x == y % M) := fun x y d M hM hx => by
    cases h : (x == y % M) with
    | true =>
      have heq := beq_iff_eq.mp h; rw [heq, Nat.mod_add_mod, beq_self_eq_true]
    | false =>
      cases h2 : ((x + d) % M == (y + d) % M) with
      | false => rfl
      | true =>
        exfalso
        have heq := beq_iff_eq.mp h2
        have hinv : ∀ (u : Nat), ((u + d) % M + (M - d % M)) % M = u % M := fun u => by
          rw [Nat.mod_add_mod]
          have h1 : u + d + (M - d % M) = u + (d / M) * M + M := by
            have hdm := Nat.div_add_mod d M
            have hdlt : d % M < M := Nat.mod_lt d hM
            rw [Nat.mul_comm] at hdm; omega
          rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_right]
        have hx2 := congrArg (fun t => (t + (M - d % M)) % M) heq
        rw [hinv x, hinv y, Nat.mod_eq_of_lt hx] at hx2
        rw [beq_iff_eq.mpr hx2] at h; exact Bool.false_ne_true h.symm
  unfold bbRow bbShiftCoord
  by_cases h : e.val < ell * m
  · simp only [h, ↓reduceDIte]
    have ha0 : e.val / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ h)
    have hb0 : e.val % m < m := Nat.mod_lt _ hm
    have he_eq : e.val = (e.val / m) * m + (e.val % m) := by
      have := Nat.div_add_mod e.val m; rw [Nat.mul_comm] at this; exact this.symm
    have hL_lt : ((e.val / m + dr) % ell) * m + ((e.val % m + dc) % m) < ell * m :=
      hlt_em _ _ (Nat.mod_lt _ hell) (Nat.mod_lt _ hm)
    -- All `R` terms are `≥ ell * m`, so all 3 `R` comparisons are `false` on both sides!
    have hR_f : ∀ (u v : Nat), u < ell * m → (u == ell * m + v) = false := fun u v hu =>
      beq_false_of_ne (by omega)
    have hadd_assoc : ∀ (x y z : Nat), x + y + z = x + (y + z) := fun _ _ _ => Nat.add_assoc _ _ _
    simp only [hadd_assoc, hR_f _ _ hL_lt, hR_f _ _ h, Bool.or_false]
    conv => rhs; rw [he_eq]
    rw [hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm)]
    have h1 : r + (dr + a1) = (r + a1) + dr := by omega
    have h2 : c + (dc + a2) = (c + a2) + dc := by omega
    have h3 : c + (dc + a3) = (c + a3) + dc := by omega
    simp only [h1, h2, h3, hshift_mod _ _ _ _ hell ha0, hshift_mod _ _ _ _ hm hb0]
  · simp only [h, ↓reduceDIte]
    have hoff : e.val - ell * m < ell * m := by have := e.isLt; omega
    have ha0 : (e.val - ell * m) / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ hoff)
    have hb0 : (e.val - ell * m) % m < m := Nat.mod_lt _ hm
    have he_eq : e.val = ell * m + (((e.val - ell * m) / m) * m + ((e.val - ell * m) % m)) := by
      have := Nat.div_add_mod (e.val - ell * m) m; rw [Nat.mul_comm] at this; omega
    have hL_f : ∀ (u v : Nat), v < ell * m → (ell * m + u == v) = false := fun u v hv =>
      beq_false_of_ne (by omega)
    have hL_f2 : ∀ (v : Nat), v < ell * m → (e.val == v) = false := fun v hv =>
      beq_false_of_ne (by omega)
    have hadd_assoc : ∀ (x y z : Nat), x + y + z = x + (y + z) := fun _ _ _ => Nat.add_assoc _ _ _
    simp only [hadd_assoc,
               hL_f _ _ (hlt_em _ _ (Nat.mod_lt _ hell) (Nat.mod_lt _ hm)),
               hL_f2 _ (hlt_em _ _ (Nat.mod_lt _ hell) (Nat.mod_lt _ hm)),
               Bool.false_or]
    conv => rhs; rw [he_eq]
    have hcancel : ∀ (u v : Nat), (ell * m + u == ell * m + v) = (u == v) := fun u v => by
      by_cases huv : u = v
      · subst huv; simp
      · rw [beq_false_of_ne (by omega), beq_false_of_ne huv]
    rw [hcancel, hcancel, hcancel, hcancel, hcancel, hcancel]
    rw [hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm),
        hpair_eq _ _ _ _ hb0 (Nat.mod_lt _ hm)]
    have h1 : c + (dc + b1) = (c + b1) + dc := by omega
    have h2 : r + (dr + b2) = (r + b2) + dr := by omega
    have h3 : r + (dr + b3) = (r + b3) + dr := by omega
    simp only [h1, h2, h3, hshift_mod _ _ _ _ hell ha0, hshift_mod _ _ _ _ hm hb0]

/-- **Theorem 6a (Master Translation-Invariant BB qLDPC Pauli-Only Theorem, `bb_pauli_only_of_origin_shifts`):**
For ANY Bivariate Bicycle CSS code `Q` on `2 ℓ m` qubits whose `X`-stabilizer space `C_2` contains
all `bbRow ell m a1 a2 a3 b1 b2 b3 r c`, if two origin-row intersections isolate one `L`-qubit
`L(aL, bL)` and one `R`-qubit `R(aR, bR)`, then EVERY preserving transversal `Z`-rotation
`α : Fin (2 * (ell * m)) → G` satisfies **`IsDyadic P 0 α`** (`θ ∈ π ℤ^{2 ℓ m}`, **Pauli `Z` ONLY!**). -/
theorem bb_pauli_only_of_origin_shifts {G : Type} (P : PhaseGrp G)
    (ell m a1 a2 a3 b1 b2 b3 : Nat) (hell : 0 < ell) (hm : 0 < m)
    {k1 k2 : Nat} (Q : CSSCode (2 * (ell * m)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow ell m a1 a2 a3 b1 b2 b3 r c))
    (daL dbL aL bL : Nat) (haL : aL < ell) (hbL : bL < m)
    (hisoL : andVec (bbRow ell m a1 a2 a3 b1 b2 b3 daL dbL) (bbRow ell m a1 a2 a3 b1 b2 b3 0 0) =
             unitVec ⟨aL * m + bL, by
               have hmul : (aL + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
               rw [Nat.succ_mul] at hmul; omega⟩)
    (daR dbR aR bR : Nat) (haR : aR < ell) (hbR : bR < m)
    (hisoR : andVec (bbRow ell m a1 a2 a3 b1 b2 b3 daR dbR) (bbRow ell m a1 a2 a3 b1 b2 b3 0 0) =
             unitVec ⟨ell * m + aR * m + bR, by
               have hmul : (aR + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
               rw [Nat.succ_mul] at hmul; omega⟩)
    {α : Fin (2 * (ell * m)) → G} (hpres : Q.Preserves P α) :
    IsDyadic P 0 α := by
  apply Q.pauli_only_of_overlap_one P _ hpres
  intro e
  have hshift_eq : ∀ (r c dr dc : Nat) (e0 : Fin (2 * (ell * m))),
      andVec (bbRow ell m a1 a2 a3 b1 b2 b3 r c) (bbRow ell m a1 a2 a3 b1 b2 b3 0 0) = unitVec e0 →
      andVec (bbRow ell m a1 a2 a3 b1 b2 b3 (r + dr) (c + dc)) (bbRow ell m a1 a2 a3 b1 b2 b3 dr dc) =
      unitVec (bbShiftCoord ell m hm hell dr dc e0) := fun r c dr dc e0 hiso => by
    funext i
    let j := bbShiftCoord ell m hm hell (ell - dr % ell) (m - dc % m) i
    have hij : bbShiftCoord ell m hm hell dr dc j = i := by
      have h1 := bbShift_inv ell m hm hell (ell - dr % ell) (m - dc % m) i
      -- Better: prove `bbShiftCoord dr dc (bbShiftCoord (ell - dr%ell) (m - dc%m) i) = i` directly!
      have hmod_inv2 : ∀ (a d M : Nat), 0 < M → a < M → ((a + (M - d % M)) % M + d) % M = a := by
        intro a d M hM ha
        rw [Nat.mod_add_mod]
        have h1 : a + (M - d % M) + d = a + (d / M) * M + M := by
          have hdm := Nat.div_add_mod d M
          have hdlt : d % M < M := Nat.mod_lt d hM
          rw [Nat.mul_comm] at hdm; omega
        rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      have hlt_em : ∀ (a b : Nat), a < ell → b < m → a * m + b < ell * m := fun a b ha hb => by
        have hmul : (a + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.succ_mul] at hmul; omega
      have hdiv_mod : ∀ (a b : Nat), b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb => by
        constructor
        · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
      dsimp only [j, bbShiftCoord]
      by_cases h : i.val < ell * m
      · simp only [h, ↓reduceDIte]
        have ha : (i.val / m + (ell - dr % ell)) % ell < ell := Nat.mod_lt _ hell
        have hb : (i.val % m + (m - dc % m)) % m < m := Nat.mod_lt _ hm
        have h1' : ((i.val / m + (ell - dr % ell)) % ell) * m + ((i.val % m + (m - dc % m)) % m) < ell * m := hlt_em _ _ ha hb
        simp only [h1', ↓reduceDIte]
        apply Fin.ext; dsimp only
        rcases hdiv_mod _ _ hb with ⟨hd1, hm1⟩
        rw [hd1, hm1]
        have ha0 : i.val / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ h)
        have hb0 : i.val % m < m := Nat.mod_lt _ hm
        rw [hmod_inv2 _ _ _ hell ha0, hmod_inv2 _ _ _ hm hb0]
        have := Nat.div_add_mod i.val m; rw [Nat.mul_comm] at this; exact this
      · simp only [h, ↓reduceDIte]
        have ha : ((i.val - ell * m) / m + (ell - dr % ell)) % ell < ell := Nat.mod_lt _ hell
        have hb : ((i.val - ell * m) % m + (m - dc % m)) % m < m := Nat.mod_lt _ hm
        have hge : ¬ (ell * m + ((i.val - ell * m) / m + (ell - dr % ell)) % ell * m + ((i.val - ell * m) % m + (m - dc % m)) % m < ell * m) := by omega
        simp only [hge, ↓reduceDIte]
        apply Fin.ext; dsimp only
        have hsub : ell * m + ((i.val - ell * m) / m + (ell - dr % ell)) % ell * m + ((i.val - ell * m) % m + (m - dc % m)) % m - ell * m =
                    ((i.val - ell * m) / m + (ell - dr % ell)) % ell * m + ((i.val - ell * m) % m + (m - dc % m)) % m := by omega
        rw [hsub]
        rcases hdiv_mod _ _ hb with ⟨hd1, hm1⟩
        rw [hd1, hm1]
        have hoff : i.val - ell * m < ell * m := by have := i.isLt; omega
        have ha0 : (i.val - ell * m) / m < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ hoff)
        have hb0 : (i.val - ell * m) % m < m := Nat.mod_lt _ hm
        rw [hmod_inv2 _ _ _ hell ha0, hmod_inv2 _ _ _ hm hb0]
        have := Nat.div_add_mod (i.val - ell * m) m; rw [Nat.mul_comm] at this; omega
    conv => lhs; rw [← hij]
    unfold andVec
    rw [bbRow_shift_equiv ell m a1 a2 a3 b1 b2 b3 hm hell r c dr dc j]
    have h0 : bbRow ell m a1 a2 a3 b1 b2 b3 (0 + dr) (0 + dc) (bbShiftCoord ell m hm hell dr dc j) =
              bbRow ell m a1 a2 a3 b1 b2 b3 0 0 j :=
      bbRow_shift_equiv ell m a1 a2 a3 b1 b2 b3 hm hell 0 0 dr dc j
    rw [Nat.zero_add, Nat.zero_add] at h0
    rw [h0]
    have hpt := congrFun hiso j
    unfold andVec at hpt
    unfold unitVec at hpt ⊢
    rw [hpt]
    by_cases hje : j = e0
    · subst hje; rw [beq_self_eq_true, hij, beq_self_eq_true]
    · have hne : i ≠ bbShiftCoord ell m hm hell dr dc e0 := fun he => by
        have := congrArg (bbShiftCoord ell m hm hell (ell - dr % ell) (m - dc % m)) he
        rw [bbShift_inv] at this; exact hje this
      rw [beq_false_of_ne hje, beq_false_of_ne hne]
  have hdiv_mod : ∀ (a b : Nat), b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb => by
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  by_cases hL : e.val < ell * m
  · let a := e.val / m
    let b := e.val % m
    have ha : a < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ hL)
    have hb : b < m := Nat.mod_lt _ hm
    let dr := (a + ell - aL) % ell
    let dc := (b + m - bL) % m
    refine ⟨bbRow ell m a1 a2 a3 b1 b2 b3 dr dc, bbRow ell m a1 a2 a3 b1 b2 b3 (daL + dr) (dbL + dc),
            hrows dr dc, Q.sub _ (hrows (daL + dr) (dbL + dc)), ?_⟩
    rw [hshift_eq daL dbL dr dc _ hisoL]
    congr 1; apply Fin.ext; dsimp only [bbShiftCoord]
    have hlt0 : aL * m + bL < ell * m := by
      have hmul : (aL + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at hmul; omega
    simp only [hlt0, ↓reduceDIte]
    rcases hdiv_mod aL bL hbL with ⟨hd0, hm0⟩
    rw [hd0, hm0]
    have ha_eq : (aL + dr) % ell = a := by
      dsimp only [dr]; rw [Nat.add_mod_mod]
      have hle : aL ≤ a + ell := Nat.le_trans (Nat.le_of_lt haL) (Nat.le_add_left ell a)
      rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hb_eq : (bL + dc) % m = b := by
      dsimp only [dc]; rw [Nat.add_mod_mod]
      have hle : bL ≤ b + m := Nat.le_trans (Nat.le_of_lt hbL) (Nat.le_add_left m b)
      rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    rw [ha_eq, hb_eq]
    have := Nat.div_add_mod e.val m; rw [Nat.mul_comm] at this; exact this
  · let off := e.val - ell * m
    have hoff : off < ell * m := by have := e.isLt; omega
    let a := off / m
    let b := off % m
    have ha : a < ell := Nat.div_lt_of_lt_mul (Nat.mul_comm ell m ▸ hoff)
    have hb : b < m := Nat.mod_lt _ hm
    let dr := (a + ell - aR) % ell
    let dc := (b + m - bR) % m
    refine ⟨bbRow ell m a1 a2 a3 b1 b2 b3 dr dc, bbRow ell m a1 a2 a3 b1 b2 b3 (daR + dr) (dbR + dc),
            hrows dr dc, Q.sub _ (hrows (daR + dr) (dbR + dc)), ?_⟩
    rw [hshift_eq daR dbR dr dc _ hisoR]
    congr 1; apply Fin.ext; dsimp only [bbShiftCoord]
    have hge0 : ¬ (ell * m + aR * m + bR < ell * m) := by omega
    simp only [hge0, ↓reduceDIte]
    have hsub0 : ell * m + aR * m + bR - ell * m = aR * m + bR := by omega
    rw [hsub0]
    rcases hdiv_mod aR bR hbR with ⟨hd0, hm0⟩
    rw [hd0, hm0]
    have ha_eq : (aR + dr) % ell = a := by
      dsimp only [dr]; rw [Nat.add_mod_mod]
      have hle : aR ≤ a + ell := Nat.le_trans (Nat.le_of_lt haR) (Nat.le_add_left ell a)
      rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hb_eq : (bR + dc) % m = b := by
      dsimp only [dc]; rw [Nat.add_mod_mod]
      have hle : bR ≤ b + m := Nat.le_trans (Nat.le_of_lt hbR) (Nat.le_add_left m b)
      rw [Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    rw [ha_eq, hb_eq]
    have := Nat.div_add_mod off m; rw [Nat.mul_comm] at this; dsimp only [off, a, b] at *; omega

/-- **Theorem 6b (Infinite Canonical IBM Bivariate Bicycle Family `A = x^3 + y + y^2`, `B = y^3 + x + x^2`, `∀ ℓ ≥ 4, m ≥ 4`):**
Simultaneously proves **`p = 0` (Pauli `Z` ONLY!)** for:
- **IBM `[[72, 12, 6]]`** (`ℓ = 6, m = 6`, lowering `p_RK = 40 → 0`),
- **IBM `[[108, 8, 10]]`** (`ℓ = 9, m = 6`, lowering `p_RK = 56 → 0`),
- **IBM Gross `[[144, 12, 12]]`** (`ℓ = 12, m = 6`, lowering `p_RK = 76 → 0`),
and all larger `(ℓ ≥ 4, m ≥ 4)` pairs (note: some pairs such as `(4,4)` and `(5,5)` have `k = 0`). -/
theorem ibmBB_canonical_pauli_only {G : Type} (P : PhaseGrp G) (ell m : Nat) (hell : 4 ≤ ell) (hm : 4 ≤ m)
    {k1 k2 : Nat} (Q : CSSCode (2 * (ell * m)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow ell m 3 1 2 3 1 2 r c))
    {α : Fin (2 * (ell * m)) → G} (hpres : Q.Preserves P α) :
    IsDyadic P 0 α := by
  have hm_pos : 0 < m := by omega
  have hell_pos : 0 < ell := by omega
  have hlt_em : ∀ (a b : Nat), a < ell → b < m → a * m + b < ell * m := fun a b ha hb => by
    have hmul : (a + 1) * m ≤ ell * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.succ_mul] at hmul; omega
  have huniq : ∀ (a1 b1 a2 b2 : Nat), b1 < m → b2 < m → a1 * m + b1 = a2 * m + b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hb1 hb2 heq
    have hmod : (a1 * m + b1) % m = (a2 * m + b2) % m := congrArg (· % m) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod
    exact ⟨Nat.eq_of_mul_eq_mul_right hm_pos (by omega), hmod⟩
  -- 1. Check `L`-isolation: `bbRow (0, 1) ⋆ bbRow (0, 0) = unitVec L(0, 2)`!
  have hisoL : andVec (bbRow ell m 3 1 2 3 1 2 0 1) (bbRow ell m 3 1 2 3 1 2 0 0) =
               unitVec ⟨0 * m + 2, by have := hlt_em 0 2 (by omega) (by omega); omega⟩ := by
    funext e; unfold andVec unitVec bbRow
    have m0e : 0 % ell = 0 := Nat.zero_mod ell
    have m0m : 0 % m = 0 := Nat.zero_mod m
    have m1e : 1 % ell = 1 := Nat.mod_eq_of_lt (by omega)
    have m2e : 2 % ell = 2 := Nat.mod_eq_of_lt (by omega)
    have m3e : 3 % ell = 3 := Nat.mod_eq_of_lt (by omega)
    have m1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    have m2m : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    have m3m : 3 % m = 3 := Nat.mod_eq_of_lt (by omega)
    have m4m : 4 % m < m := Nat.mod_lt 4 hm_pos
    have h4_ne_3 : 4 % m ≠ 3 := by
      by_cases h4 : 4 < m
      · rw [Nat.mod_eq_of_lt h4]; omega
      · have hm4 : m = 4 := by omega
        rw [hm4]; omega
    dsimp only
    rw [m0e, m0m, m1e, m2e, m3e, m1m, m2m, m3m]
    by_cases he : e.val = 2
    · have he_eq : e = ⟨0 * m + 2, by have := hlt_em 0 2 (by omega) (by omega); omega⟩ := Fin.ext (by simp [he])
      rw [he_eq, beq_self_eq_true]; simp
    · have hne : e ≠ ⟨0 * m + 2, by have := hlt_em 0 2 (by omega) (by omega); omega⟩ := fun h => he (by have := congrArg Fin.val h; simpa using this)
      rw [beq_false_of_ne hne]
      have hL1 := hlt_em 3 1 (by omega) (by omega)
      have hL2 := hlt_em 0 2 (by omega) (by omega)
      have hL3 := hlt_em 0 3 (by omega) (by omega)
      have hL4 := hlt_em 3 0 (by omega) (by omega)
      have hL5 := hlt_em 0 1 (by omega) (by omega)
      cases hst : (((e.val == 3 * m + 1) || (e.val == 0 * m + 2) || (e.val == 0 * m + 3) ||
                    (e.val == ell * m + 0 * m + 4 % m) || (e.val == ell * m + 1 * m + 1) || (e.val == ell * m + 2 * m + 1)) &&
                   ((e.val == 3 * m + 0) || (e.val == 0 * m + 1) || (e.val == 0 * m + 2) ||
                    (e.val == ell * m + 0 * m + 3) || (e.val == ell * m + 1 * m + 0) || (e.val == ell * m + 2 * m + 0))) with
      | false => rfl
      | true =>
        exfalso
        rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB
        rcases hA with ((((eA | eA) | eA) | eA) | eA) | eA <;> rcases hB with ((((eB | eB) | eB) | eB) | eB) | eB
        all_goals
          first
          | exact he (by omega)
          | (have := huniq 3 1 3 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 3 1 0 1 (by omega) (by omega) (by omega); omega)
          | (have := huniq 0 3 3 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 0 3 0 1 (by omega) (by omega) (by omega); omega)
          | (have := huniq 0 (4 % m) 0 3 m4m (by omega) (by omega); exact h4_ne_3 this.2)
          | (have := huniq 0 (4 % m) 1 0 m4m (by omega) (by omega); omega)
          | (have := huniq 0 (4 % m) 2 0 m4m (by omega) (by omega); omega)
          | (have := huniq 1 1 0 3 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 1 1 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 1 2 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 2 1 0 3 (by omega) (by omega) (by omega); omega)
          | (have := huniq 2 1 1 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 2 1 2 0 (by omega) (by omega) (by omega); omega)
          | omega
  -- 2. Check `R`-isolation: `bbRow (1, 0) ⋆ bbRow (0, 0) = unitVec R(2, 0)`!
  have hisoR : andVec (bbRow ell m 3 1 2 3 1 2 1 0) (bbRow ell m 3 1 2 3 1 2 0 0) =
               unitVec ⟨ell * m + 2 * m + 0, by have := hlt_em 2 0 (by omega) (by omega); omega⟩ := by
    funext e; unfold andVec unitVec bbRow
    have m0e : 0 % ell = 0 := Nat.zero_mod ell
    have m0m : 0 % m = 0 := Nat.zero_mod m
    have m1e : 1 % ell = 1 := Nat.mod_eq_of_lt (by omega)
    have m2e : 2 % ell = 2 := Nat.mod_eq_of_lt (by omega)
    have m3e : 3 % ell = 3 := Nat.mod_eq_of_lt (by omega)
    have m1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    have m2m : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    have m3m : 3 % m = 3 := Nat.mod_eq_of_lt (by omega)
    have m4e : 4 % ell < ell := Nat.mod_lt 4 hell_pos
    have h4_ne_3 : 4 % ell ≠ 3 := by
      by_cases h4 : 4 < ell
      · rw [Nat.mod_eq_of_lt h4]; omega
      · have he4 : ell = 4 := by omega
        rw [he4]; omega
    dsimp only
    rw [m0e, m0m, m1e, m2e, m3e, m1m, m2m, m3m]
    by_cases he : e.val = ell * m + 2 * m
    · have he_eq : e = ⟨ell * m + 2 * m + 0, by have := hlt_em 2 0 (by omega) (by omega); omega⟩ := Fin.ext (by omega)
      rw [he_eq, beq_self_eq_true]; simp
    · have hne : e ≠ ⟨ell * m + 2 * m + 0, by have := hlt_em 2 0 (by omega) (by omega); omega⟩ := fun h => he (by have := congrArg Fin.val h; dsimp at this; omega)
      rw [beq_false_of_ne hne]
      have hL1 := hlt_em (4 % ell) 0 m4e (by omega)
      have hL2 := hlt_em 1 1 (by omega) (by omega)
      have hL3 := hlt_em 1 2 (by omega) (by omega)
      have hL4 := hlt_em 3 0 (by omega) (by omega)
      have hL5 := hlt_em 0 1 (by omega) (by omega)
      have hL6 := hlt_em 0 2 (by omega) (by omega)
      cases hst : (((e.val == (4 % ell) * m + 0) || (e.val == 1 * m + 1) || (e.val == 1 * m + 2) ||
                    (e.val == ell * m + 1 * m + 3) || (e.val == ell * m + 2 * m + 0) || (e.val == ell * m + 3 * m + 0)) &&
                   ((e.val == 3 * m + 0) || (e.val == 0 * m + 1) || (e.val == 0 * m + 2) ||
                    (e.val == ell * m + 0 * m + 3) || (e.val == ell * m + 1 * m + 0) || (e.val == ell * m + 2 * m + 0))) with
      | false => rfl
      | true =>
        exfalso
        rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB
        rcases hA with ((((eA | eA) | eA) | eA) | eA) | eA <;> rcases hB with ((((eB | eB) | eB) | eB) | eB) | eB
        all_goals
          first
          | exact he (by omega)
          | (have := huniq (4 % ell) 0 3 0 (by omega) (by omega) (by omega); exact h4_ne_3 this.1)
          | (have := huniq (4 % ell) 0 0 1 (by omega) (by omega) (by omega); omega)
          | (have := huniq (4 % ell) 0 0 2 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 1 3 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 1 0 1 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 1 0 2 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 2 3 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 2 0 1 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 2 0 2 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 3 0 3 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 3 1 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 1 3 2 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 3 0 0 3 (by omega) (by omega) (by omega); omega)
          | (have := huniq 3 0 1 0 (by omega) (by omega) (by omega); omega)
          | (have := huniq 3 0 2 0 (by omega) (by omega) (by omega); omega)
          | omega
  exact bb_pauli_only_of_origin_shifts P ell m 3 1 2 3 1 2 hell_pos hm_pos Q hrows
    0 1 0 2 (by omega) (by omega) hisoL 1 0 2 0 (by omega) (by omega) hisoR hpres

/-- Concrete instantiation: **IBM `[[72, 12, 6]]`** (`p_RK = 40 → p = 0`, Pauli-only). -/
theorem ibmBB72_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (6 * 6)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow 6 6 3 1 2 3 1 2 r c))
    {α : Fin (2 * (6 * 6)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α :=
  ibmBB_canonical_pauli_only P 6 6 (by omega) (by omega) Q hrows hpres

/-- Concrete instantiation: **IBM `[[108, 8, 10]]`** (`p_RK = 56 → p = 0`, Pauli-only). -/
theorem ibmBB108_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (9 * 6)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow 9 6 3 1 2 3 1 2 r c))
    {α : Fin (2 * (9 * 6)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α :=
  ibmBB_canonical_pauli_only P 9 6 (by omega) (by omega) Q hrows hpres

/-- Concrete instantiation: **IBM Gross `[[144, 12, 12]]`** (`p_RK = 76 → p = 0`, Pauli-only). -/
theorem ibmBB144_gross_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (12 * 6)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow 12 6 3 1 2 3 1 2 r c))
    {α : Fin (2 * (12 * 6)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α :=
  ibmBB_canonical_pauli_only P 12 6 (by omega) (by omega) Q hrows hpres

/-- Concrete instantiation: **IBM `[[90, 8, 10]]`** (`ℓ=15, m=3, A=x^9+y+y^2, B=1+x^2+x^7`: `p_RK = 47 → p = 0`). -/
theorem ibmBB90_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (15 * 3)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow 15 3 9 1 2 0 2 7 r c))
    {α : Fin (2 * (15 * 3)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α := by
  have hisoL : andVec (bbRow 15 3 9 1 2 0 2 7 0 1) (bbRow 15 3 9 1 2 0 2 7 0 0) = unitVec ⟨0 * 3 + 2, by omega⟩ := by
    funext e; unfold andVec unitVec bbRow; dsimp only
    by_cases he : e.val = 2
    · have he_eq : e = ⟨2, by omega⟩ := Fin.ext he
      rw [he_eq, beq_self_eq_true]; rfl
    · have hne : e ≠ ⟨2, by omega⟩ := fun h => he (congrArg Fin.val h)
      rw [beq_false_of_ne hne]
      cases hst : (((e.val == 28) || (e.val == 2) || (e.val == 0) || (e.val == 46) || (e.val == 52) || (e.val == 67)) &&
                   ((e.val == 27) || (e.val == 1) || (e.val == 2) || (e.val == 45) || (e.val == 51) || (e.val == 66))) with
      | false => rfl
      | true =>
        exfalso; rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB; omega
  have hisoR : andVec (bbRow 15 3 9 1 2 0 2 7 2 0) (bbRow 15 3 9 1 2 0 2 7 0 0) = unitVec ⟨15 * 3 + 2 * 3 + 0, by omega⟩ := by
    funext e; unfold andVec unitVec bbRow; dsimp only
    by_cases he : e.val = 51
    · have he_eq : e = ⟨51, by omega⟩ := Fin.ext he
      rw [he_eq, beq_self_eq_true]; rfl
    · have hne : e ≠ ⟨51, by omega⟩ := fun h => he (congrArg Fin.val h)
      rw [beq_false_of_ne hne]
      cases hst : (((e.val == 33) || (e.val == 7) || (e.val == 8) || (e.val == 51) || (e.val == 57) || (e.val == 72)) &&
                   ((e.val == 27) || (e.val == 1) || (e.val == 2) || (e.val == 45) || (e.val == 51) || (e.val == 66))) with
      | false => rfl
      | true =>
        exfalso; rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB; omega
  exact bb_pauli_only_of_origin_shifts P 15 3 9 1 2 0 2 7 (by omega) (by omega) Q hrows
    0 1 0 2 (by omega) (by omega) hisoL 2 0 2 0 (by omega) (by omega) hisoR hpres

/-- Concrete instantiation: **IBM Two-Gross `[[288, 12, 18]]`** (`ℓ=12, m=12, A=x^3+y^2+y^7, B=y^3+x+x^2`: `p_RK = 148 → p = 0`). -/
theorem ibmBB288_two_gross_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (12 * 12)) k1 k2)
    (hrows : ∀ r c : Nat, Q.C2.InCode (bbRow 12 12 3 2 7 3 1 2 r c))
    {α : Fin (2 * (12 * 12)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α := by
  have hisoL : andVec (bbRow 12 12 3 2 7 3 1 2 0 5) (bbRow 12 12 3 2 7 3 1 2 0 0) = unitVec ⟨0 * 12 + 7, by omega⟩ := by
    funext e; unfold andVec unitVec bbRow; dsimp only
    by_cases he : e.val = 7
    · have he_eq : e = ⟨7, by omega⟩ := Fin.ext he
      rw [he_eq, beq_self_eq_true]; rfl
    · have hne : e ≠ ⟨7, by omega⟩ := fun h => he (congrArg Fin.val h)
      rw [beq_false_of_ne hne]
      cases hst : (((e.val == 41) || (e.val == 7) || (e.val == 0) || (e.val == 152) || (e.val == 161) || (e.val == 173)) &&
                   ((e.val == 36) || (e.val == 2) || (e.val == 7) || (e.val == 147) || (e.val == 156) || (e.val == 168))) with
      | false => rfl
      | true =>
        exfalso; rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB; omega
  have hisoR : andVec (bbRow 12 12 3 2 7 3 1 2 1 0) (bbRow 12 12 3 2 7 3 1 2 0 0) = unitVec ⟨12 * 12 + 2 * 12 + 0, by omega⟩ := by
    funext e; unfold andVec unitVec bbRow; dsimp only
    by_cases he : e.val = 168
    · have he_eq : e = ⟨168, by omega⟩ := Fin.ext he
      rw [he_eq, beq_self_eq_true]; rfl
    · have hne : e ≠ ⟨168, by omega⟩ := fun h => he (congrArg Fin.val h)
      rw [beq_false_of_ne hne]
      cases hst : (((e.val == 48) || (e.val == 14) || (e.val == 19) || (e.val == 159) || (e.val == 168) || (e.val == 180)) &&
                   ((e.val == 36) || (e.val == 2) || (e.val == 7) || (e.val == 147) || (e.val == 156) || (e.val == 168))) with
      | false => rfl
      | true =>
        exfalso; rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB; omega
  exact bb_pauli_only_of_origin_shifts P 12 12 3 2 7 3 1 2 (by omega) (by omega) Q hrows
    0 5 0 7 (by omega) (by omega) hisoL 1 0 2 0 (by omega) (by omega) hisoR hpres

/-! ## Section 2: Binary Golay `[[23, 1, 7]]` CSS Code (`p_EXACT = 1` vs `p_RK = 10`!) -/

/-- Generator polynomial `g(x) = 1 + x + x^5 + x^6 + x^7 + x^9 + x^11` of the binary Golay `[23, 12, 7]` code. -/
def golayGen : BinVec 23 := fun i =>
  (i.val == 0) || (i.val == 1) || (i.val == 5) || (i.val == 6) ||
  (i.val == 7) || (i.val == 9) || (i.val == 11)

/-- Cyclic shift right by `s` positions modulo `23`. -/
def shift23 (v : BinVec 23) (s : Nat) : BinVec 23 := fun i =>
  v ⟨(i.val + 23 - s % 23) % 23, Nat.mod_lt _ (by omega)⟩

/-- Binary Golay `[[23, 1, 7]]` CSS code: `C_1 = [23, 12, 7]` cyclic Golay, `C_2 = [23, 11, 8]` even-weight subcode. -/
def golayCode : CSSCode 23 12 11 where
  C1 := { basis := fun r => shift23 golayGen r.val }
  C2 := { basis := fun r => xorVec (shift23 golayGen (r.val + 1)) golayGen }
  sub := by
    rintro _ ⟨a, rfl⟩
    have hgen : ∀ (m : Nat) (f : Fin m → BinVec 23), (∀ t, (⟨fun r => shift23 golayGen r.val⟩ : BinCode 23 12).InCode (f t)) →
        (⟨fun r => shift23 golayGen r.val⟩ : BinCode 23 12).InCode (fun i => xorFin m (fun t => f t i)) := by
      intro m; induction m with
      | zero => intro _ _; exact BinCode.zero_inCode _
      | succ m ihm =>
        intro f hf
        exact BinCode.xor_inCode _ (ihm (fun t => f t.castSucc) (fun t => hf t.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)
    refine hgen 11 (fun t i => a t && xorVec (shift23 golayGen (t.val + 1)) golayGen i) (fun t => ?_)
    cases a t with
    | false => exact BinCode.zero_inCode _
    | true =>
      have h1 : (⟨fun r => shift23 golayGen r.val⟩ : BinCode 23 12).InCode (shift23 golayGen (t.val + 1)) :=
        BinCode.basis_inCode _ ⟨t.val + 1, by have := t.isLt; omega⟩
      have h0 : (⟨fun r => shift23 golayGen r.val⟩ : BinCode 23 12).InCode golayGen := by
        have hb := BinCode.basis_inCode (⟨fun r => shift23 golayGen r.val⟩ : BinCode 23 12) ⟨0, by omega⟩
        dsimp only at hb
        have heq : shift23 golayGen 0 = golayGen := funext fun i => by
          dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
          have hi : i.val < 23 := i.isLt
          exact (by rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi] : (i.val + 23 - 0 % 23) % 23 = i.val)
        rw [heq] at hb; exact hb
      exact BinCode.xor_inCode _ h1 h0

private theorem fin23_eq_of_all (f g : BinVec 23)
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩) (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩) (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩)
    (h4 : f ⟨4, by omega⟩ = g ⟨4, by omega⟩) (h5 : f ⟨5, by omega⟩ = g ⟨5, by omega⟩)
    (h6 : f ⟨6, by omega⟩ = g ⟨6, by omega⟩) (h7 : f ⟨7, by omega⟩ = g ⟨7, by omega⟩)
    (h8 : f ⟨8, by omega⟩ = g ⟨8, by omega⟩) (h9 : f ⟨9, by omega⟩ = g ⟨9, by omega⟩)
    (h10 : f ⟨10, by omega⟩ = g ⟨10, by omega⟩) (h11 : f ⟨11, by omega⟩ = g ⟨11, by omega⟩)
    (h12 : f ⟨12, by omega⟩ = g ⟨12, by omega⟩) (h13 : f ⟨13, by omega⟩ = g ⟨13, by omega⟩)
    (h14 : f ⟨14, by omega⟩ = g ⟨14, by omega⟩) (h15 : f ⟨15, by omega⟩ = g ⟨15, by omega⟩)
    (h16 : f ⟨16, by omega⟩ = g ⟨16, by omega⟩) (h17 : f ⟨17, by omega⟩ = g ⟨17, by omega⟩)
    (h18 : f ⟨18, by omega⟩ = g ⟨18, by omega⟩) (h19 : f ⟨19, by omega⟩ = g ⟨19, by omega⟩)
    (h20 : f ⟨20, by omega⟩ = g ⟨20, by omega⟩) (h21 : f ⟨21, by omega⟩ = g ⟨21, by omega⟩)
    (h22 : f ⟨22, by omega⟩ = g ⟨22, by omega⟩) : f = g := by
  funext ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | 16, _ => exact h16 | 17, _ => exact h17 | 18, _ => exact h18 | 19, _ => exact h19
  | 20, _ => exact h20 | 21, _ => exact h21 | 22, _ => exact h22 | _ + 23, hv => omega

private theorem shift23_add (v : BinVec 23) (a b : Nat) :
    shift23 (shift23 v a) b = shift23 v (a + b) := by
  funext i; unfold shift23; congr 1; apply Fin.ext; dsimp only
  have ha : a % 23 < 23 := Nat.mod_lt a (by omega)
  have hb : b % 23 < 23 := Nat.mod_lt b (by omega)
  have hi : i.val < 23 := i.isLt
  have h1 : ((i.val + 23 - b % 23) % 23 + 23 - a % 23) % 23 = (i.val + 46 - (a % 23 + b % 23)) % 23 := by
    have : (i.val + 23 - b % 23) % 23 + 23 - a % 23 = (i.val + 23 - b % 23) % 23 + (23 - a % 23) := by omega
    rw [this, Nat.mod_add_mod]
    have h2 : i.val + 23 - b % 23 + (23 - a % 23) = i.val + 46 - (a % 23 + b % 23) := by omega
    rw [h2]
  rw [h1]
  have hab : (a + b) % 23 = (a % 23 + b % 23) % 23 := Nat.add_mod a b 23
  rw [hab]
  by_cases hlt : a % 23 + b % 23 < 23
  · rw [Nat.mod_eq_of_lt hlt]
    have : i.val + 46 - (a % 23 + b % 23) = (i.val + 23 - (a % 23 + b % 23)) + 23 := by omega
    rw [this, Nat.add_mod_right]
  · have hsub : (a % 23 + b % 23) % 23 = a % 23 + b % 23 - 23 := by
      have h23 : a % 23 + b % 23 = (a % 23 + b % 23 - 23) + 23 := by omega
      conv => lhs; rw [h23]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have : i.val + 46 - (a % 23 + b % 23) = i.val + 23 - (a % 23 + b % 23 - 23) := by omega
    rw [this]

private theorem shift23_xor (u v : BinVec 23) (s : Nat) :
    shift23 (xorVec u v) s = xorVec (shift23 u s) (shift23 v s) := rfl

private theorem shift23_and (u v : BinVec 23) (s : Nat) :
    shift23 (andVec u v) s = andVec (shift23 u s) (shift23 v s) := rfl

private theorem shift23_unit0 (j : Fin 23) : shift23 (unitVec ⟨0, by omega⟩) j.val = unitVec j := by
  funext i; unfold shift23 unitVec
  have hj : j.val < 23 := j.isLt
  have hi : i.val < 23 := i.isLt
  by_cases hij : i = j
  · subst hij; rw [beq_self_eq_true]
    have h0 : (i.val + 23 - i.val % 23) % 23 = 0 := by
      rw [Nat.mod_eq_of_lt hi]
      have : i.val + 23 - i.val = 23 := by omega
      rw [this]
    have heq : (⟨(i.val + 23 - i.val % 23) % 23, Nat.mod_lt _ (by omega)⟩ : Fin 23) = ⟨0, by omega⟩ := Fin.ext h0
    rw [heq, beq_self_eq_true]
  · rw [beq_false_of_ne hij]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hnz : (i.val + 23 - j.val % 23) % 23 ≠ 0 := by
      rw [Nat.mod_eq_of_lt hj]
      by_cases hlt : j.val < i.val
      · have : i.val + 23 - j.val = (i.val - j.val) + 23 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact beq_false_of_ne (fun h => hnz (congrArg Fin.val h))

private theorem golayC1_shift1_closed {v : BinVec 23} (hv : golayCode.C1.InCode v) :
    golayCode.C1.InCode (shift23 v 1) := by
  have h12 : golayCode.C1.InCode (shift23 golayGen 12) := by
    let mask12 : BinVec 12 := fun r =>
      (r.val == 0) || (r.val == 1) || (r.val == 2) || (r.val == 3) ||
      (r.val == 4) || (r.val == 7) || (r.val == 10)
    refine ⟨mask12, ?_⟩
    apply fin23_eq_of_all <;> rfl
  rcases hv with ⟨a, rfl⟩
  have hgen : ∀ (m : Nat) (f : Fin m → BinVec 23), (∀ t, golayCode.C1.InCode (f t)) →
      golayCode.C1.InCode (fun i => xorFin m (fun t => f t i)) := by
    intro m; induction m with
    | zero => intro _ _; exact golayCode.C1.zero_inCode
    | succ m ihm =>
      intro f hf
      exact golayCode.C1.xor_inCode (ihm (fun t => f t.castSucc) (fun t => hf t.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)
  have heq : shift23 (golayCode.C1.encode a) 1 = fun i => xorFin 12 (fun r => a r && shift23 golayGen (r.val + 1) i) := by
    funext i; unfold shift23 BinCode.encode; dsimp only [golayCode]
    apply xorFin_congr; intro r
    have := congrFun (shift23_add golayGen r.val 1) i
    dsimp only [shift23] at this ⊢; rw [this]
  rw [heq]
  refine hgen 12 (fun r i => a r && shift23 golayGen (r.val + 1) i) (fun r => ?_)
  cases a r with
  | false => exact golayCode.C1.zero_inCode
  | true =>
    by_cases hr : r.val + 1 < 12
    · exact golayCode.C1.basis_inCode ⟨r.val + 1, hr⟩
    · have hr11 : r.val + 1 = 12 := by have := r.isLt; omega
      rw [hr11]; exact h12

private theorem golayC1_shift_closed {v : BinVec 23} (hv : golayCode.C1.InCode v) (s : Nat) :
    golayCode.C1.InCode (shift23 v s) := by
  induction s with
  | zero =>
    have heq : shift23 v 0 = v := funext fun i => by
      dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
      have hi : i.val < 23 := i.isLt
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [heq]; exact hv
  | succ s ih =>
    rw [← shift23_add v s 1]; exact golayC1_shift1_closed ih

private theorem golayC2_shift1_closed {v : BinVec 23} (hv : golayCode.C2.InCode v) :
    golayCode.C2.InCode (shift23 v 1) := by
  have h11 : golayCode.C2.InCode (shift23 (golayCode.C2.basis ⟨10, by omega⟩) 1) := by
    let mask11 : BinVec 11 := fun r =>
      (r.val == 1) || (r.val == 2) || (r.val == 3) || (r.val == 6) || (r.val == 9)
    refine ⟨mask11, ?_⟩
    apply fin23_eq_of_all <;> rfl
  rcases hv with ⟨a, rfl⟩
  have hgen : ∀ (m : Nat) (f : Fin m → BinVec 23), (∀ t, golayCode.C2.InCode (f t)) →
      golayCode.C2.InCode (fun i => xorFin m (fun t => f t i)) := by
    intro m; induction m with
    | zero => intro _ _; exact golayCode.C2.zero_inCode
    | succ m ihm =>
      intro f hf
      exact golayCode.C2.xor_inCode (ihm (fun t => f t.castSucc) (fun t => hf t.castSucc)) (hf ⟨m, Nat.lt_succ_self m⟩)
  have heq : shift23 (golayCode.C2.encode a) 1 = fun i => xorFin 11 (fun r => a r && shift23 (golayCode.C2.basis r) 1 i) := rfl
  rw [heq]
  refine hgen 11 (fun r i => a r && shift23 (golayCode.C2.basis r) 1 i) (fun r => ?_)
  cases a r with
  | false => exact golayCode.C2.zero_inCode
  | true =>
    by_cases hr : r.val + 1 < 11
    · have hcomb : shift23 (golayCode.C2.basis r) 1 =
          xorVec (golayCode.C2.basis ⟨r.val + 1, hr⟩) (golayCode.C2.basis ⟨0, by omega⟩) := by
        funext i
        change xor (shift23 (shift23 golayGen (r.val + 1)) 1 i) (shift23 golayGen 1 i) =
               xor (xor (shift23 golayGen (r.val + 1 + 1) i) (golayGen i)) (xor (shift23 golayGen 1 i) (golayGen i))
        rw [shift23_add]
        cases shift23 golayGen (r.val + 1 + 1) i <;> cases shift23 golayGen 1 i <;> cases golayGen i <;> rfl
      rw [hcomb]
      exact golayCode.C2.xor_inCode (golayCode.C2.basis_inCode ⟨r.val + 1, hr⟩) (golayCode.C2.basis_inCode ⟨0, by omega⟩)
    · have hr10 : r = ⟨10, by omega⟩ := Fin.ext (by dsimp only; have := r.isLt; omega)
      rw [hr10]; exact h11

private theorem golayC2_shift_closed {v : BinVec 23} (hv : golayCode.C2.InCode v) (s : Nat) :
    golayCode.C2.InCode (shift23 v s) := by
  induction s with
  | zero =>
    have heq : shift23 v 0 = v := funext fun i => by
      dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
      have hi : i.val < 23 := i.isLt
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [heq]; exact hv
  | succ s ih =>
    rw [← shift23_add v s 1]; exact golayC2_shift1_closed ih

/-- **Theorem 6c (Exact Certification of Binary Golay `[[23, 1, 7]]`, `golayCode_exact_p1`):**
Proves BOTH directions simultaneously with zero `decide` / `native_decide`:
1. **Exact Upper Bound (`p ≤ 1`, Clifford `S/Z` ONLY):** EVERY preserving `α : Fin 23 → G` satisfies
   `IsDyadic P 1 α` (`4 • (α j) ∈ ℤ`, lowering `p_RK = 10` and `p_short = 5` to exact `1`).
2. **Exact Physical & Logical Sharpness (`p ≥ 1`):** uniform transversal `S = R_Z(π / 2)^{⊗ 23}`
   (`α_U(i) = 1 / 4`) **PRESERVES `golayCode`** via Theorem 3b (`4 ∣ wt(x)` for all `x ∈ C_2` and
   `2 ∣ wt(u ⋆ x)` for all `u ∈ C_1, x ∈ C_2`), AND satisfies BOTH `¬ IsDyadic qPhaseGrp 0 α_U` AND
   `¬ golayCode.LogicalPhaseDyadic qPhaseGrp 0 α_U`! -/
theorem golayCode_exact_p1 :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin 23 → G),
      golayCode.Preserves P α → IsDyadic P 1 α) ∧
    (∃ αU : Fin 23 → QVal,
      golayCode.Preserves qPhaseGrp αU ∧
      ¬ IsDyadic qPhaseGrp 0 αU ∧
      ¬ golayCode.LogicalPhaseDyadic qPhaseGrp 0 αU) := by
  constructor
  · -- Part 1: Upper bound `IsDyadic P 1 α` via cyclic isolation `r_j ≤ 2`!
    intro G P α hpres j
    let x0 : BinVec 23 := golayCode.C2.basis ⟨0, by omega⟩
    let u0 : BinVec 23 := xorVec (golayCode.C1.basis ⟨4, by omega⟩) (golayCode.C1.basis ⟨0, by omega⟩)
    let v0 : BinVec 23 := golayCode.C1.basis ⟨0, by omega⟩
    have hx0 : golayCode.C2.InCode x0 := golayCode.C2.basis_inCode ⟨0, by omega⟩
    have hu0 : golayCode.C1.InCode u0 :=
      golayCode.C1.xor_inCode (golayCode.C1.basis_inCode ⟨4, by omega⟩) (golayCode.C1.basis_inCode ⟨0, by omega⟩)
    have hv0 : golayCode.C1.InCode v0 := golayCode.C1.basis_inCode ⟨0, by omega⟩
    have hiso0 : andVec v0 (andVec u0 x0) = unitVec ⟨0, by omega⟩ := by
      apply fin23_eq_of_all <;> rfl
    let us : Fin 2 → BinVec 23 := fun t => if t.val = 0 then shift23 u0 j.val else shift23 v0 j.val
    have hus_in : ∀ t : Fin 2, golayCode.C1.InCode (us t) := fun t => by
      dsimp only [us]; by_cases h : t.val = 0 <;> simp only [h, ↓reduceIte]
      · exact golayC1_shift_closed hu0 j.val
      · exact golayC1_shift_closed hv0 j.val
    have hiso_j : andFold 2 us (shift23 x0 j.val) = unitVec j := by
      change andVec (shift23 v0 j.val) (andVec (shift23 u0 j.val) (shift23 x0 j.val)) = unitVec j
      rw [← shift23_and, ← shift23_and, hiso0, shift23_unit0 j]
    exact golayCode.dyadic_at_of_isolation P hpres j 2 us (shift23 x0 j.val) hus_in (golayC2_shift_closed hx0 j.val) hiso_j
  · -- Part 2: Exact sharpness via uniform `S = R_Z(π / 2)^{⊗ 23}` (`α_U = 1 / 4`)!
    let αU : Fin 23 → QVal := fun _ => qMk 1 (2 ^ (1 + 1)) (Nat.pow_pos (by omega))
    -- Step 2a: Prove `dotMod2 (C1.basis r) (C1.basis s) = true` for ALL `r, s : Fin 12` via cyclic invariance!
    have hdot_shift1 : ∀ (u v : BinVec 23), dotMod2 (shift23 u 1) (shift23 v 1) = dotMod2 u v := by
      intro u v
      have hxor_shift : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
          xorFin (m + 1) (fun i => if i.val = 0 then f ⟨m, Nat.lt_succ_self m⟩ else f ⟨i.val - 1, by have := i.isLt; omega⟩) =
          xorFin (m + 1) f := by
        intro m f
        have hstep : ∀ (k : Nat) (hk : k ≤ m),
            xorFin (k + 1) (fun i : Fin (k + 1) =>
              if i.val = 0 then f ⟨m, Nat.lt_succ_self m⟩ else f ⟨i.val - 1, by have := i.isLt; omega⟩) =
            xor (f ⟨m, Nat.lt_succ_self m⟩) (xorFin k (fun i : Fin k => f ⟨i.val, by have := i.isLt; omega⟩)) := by
          intro k; induction k with
          | zero =>
            intro _; dsimp only [xorFin]; simp only [↓reduceIte, Bool.false_xor, Bool.xor_false]
          | succ k ihk =>
            intro hk
            conv => lhs; unfold xorFin
            dsimp only
            simp only [Fin.val_castSucc]
            rw [ihk (by omega)]
            have hne0 : ¬ (k + 1 = 0) := by omega
            simp only [hne0, ↓reduceIte]
            conv => rhs; arg 2; unfold xorFin
            have hassoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by
              intro a b c; cases a <;> cases b <;> cases c <;> rfl
            rw [hassoc]; rfl
        rw [hstep m (Nat.le_refl m)]
        conv => rhs; unfold xorFin
        have hcomm : ∀ a b : Bool, xor a b = xor b a := by intro a b; cases a <;> cases b <;> rfl
        rw [hcomm]; rfl
      unfold dotMod2
      have hcongr : xorFin 23 (fun i => shift23 u 1 i && shift23 v 1 i) =
          xorFin 23 (fun i => if i.val = 0 then u ⟨22, by omega⟩ && v ⟨22, by omega⟩
                              else u ⟨i.val - 1, by have := i.isLt; omega⟩ && v ⟨i.val - 1, by have := i.isLt; omega⟩) :=
        xorFin_congr fun i => by
          unfold shift23
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte]
          · simp only [hi0, ↓reduceIte]
            have hsub : (i.val + 23 - 1 % 23) % 23 = i.val - 1 := by
              have hi : i.val < 23 := i.isLt
              have h1 : i.val + 23 - 1 % 23 = (i.val - 1) + 23 := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have heq : (⟨(i.val + 23 - 1 % 23) % 23, Nat.mod_lt _ (by omega)⟩ : Fin 23) = ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext hsub
            rw [heq]
      rw [hcongr]
      exact hxor_shift 22 (fun i => u i && v i)
    have hdot_shift : ∀ (s : Nat) (u v : BinVec 23), dotMod2 (shift23 u s) (shift23 v s) = dotMod2 u v := by
      intro s; induction s with
      | zero =>
        intro u v
        have h0 : ∀ w : BinVec 23, shift23 w 0 = w := fun w => funext fun i => by
          dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
          have hi : i.val < 23 := i.isLt
          rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [h0 u, h0 v]
      | succ s ihs =>
        intro u v
        rw [← shift23_add u s 1, ← shift23_add v s 1, hdot_shift1, ihs u v]
    have hdot_0 : ∀ k : Nat, k < 12 → dotMod2 golayGen (shift23 golayGen k) = true := by
      intro k hk
      match k, hk with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
      | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | _ + 12, hk => omega
    have hdot_C1 : ∀ r s : Fin 12, dotMod2 (golayCode.C1.basis r) (golayCode.C1.basis s) = true := by
      intro r s
      change dotMod2 (shift23 golayGen r.val) (shift23 golayGen s.val) = true
      by_cases hrs : r.val ≤ s.val
      · have hs_eq : s.val = (s.val - r.val) + r.val := by omega
        rw [hs_eq, ← shift23_add golayGen (s.val - r.val) r.val]
        have h0 : shift23 golayGen 0 = golayGen := funext fun i => by
          dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
          have hi : i.val < 23 := i.isLt
          rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hr_eq : shift23 golayGen r.val = shift23 (shift23 golayGen 0) r.val := by rw [h0]
        rw [hr_eq, hdot_shift r.val, h0]
        exact hdot_0 (s.val - r.val) (by have := s.isLt; omega)
      · rw [dotMod2_comm]
        have hr_eq : r.val = (r.val - s.val) + s.val := by omega
        rw [hr_eq, ← shift23_add golayGen (r.val - s.val) s.val]
        have h0 : shift23 golayGen 0 = golayGen := funext fun i => by
          dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
          have hi : i.val < 23 := i.isLt
          rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hs_eq : shift23 golayGen s.val = shift23 (shift23 golayGen 0) s.val := by rw [h0]
        rw [hs_eq, hdot_shift s.val, h0]
        exact hdot_0 (r.val - s.val) (by have := r.isLt; omega)
    -- Step 2b: Every `u ∈ C_1` and `x ∈ C_2` are orthogonal (`dotMod2 u x = false`), hence `2 ∣ wt(u ⋆ x)`!
    have horth_basis : ∀ (r : Fin 12) (t : Fin 11), dotMod2 (golayCode.C1.basis r) (golayCode.C2.basis t) = false := fun r t => by
      have h0 : shift23 golayGen 0 = golayGen := funext fun i => by
        dsimp only [shift23]; congr 1; apply Fin.ext; dsimp only
        have hi : i.val < 23 := i.isLt
        rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hbasis_eq : golayCode.C2.basis t = xorVec (golayCode.C1.basis ⟨t.val + 1, by have := t.isLt; omega⟩) (golayCode.C1.basis ⟨0, by omega⟩) := by
        dsimp only [golayCode]; rw [h0]
      rw [hbasis_eq, dotMod2_xor_right, hdot_C1 r ⟨t.val + 1, by have := t.isLt; omega⟩, hdot_C1 r ⟨0, by omega⟩]; rfl
    have hdot_xorFin : ∀ {m : Nat} (v : BinVec 23) (f : Fin m → BinVec 23),
        (∀ t, dotMod2 v (f t) = false) → dotMod2 v (fun i => xorFin m (fun t => f t i)) = false := by
      intro m; induction m with
      | zero =>
        intro v _ _; unfold dotMod2
        rw [xorFin_congr (g := fun _ => false) (fun i => by dsimp only [xorFin]; exact Bool.and_false _), xorFin_false]
      | succ m ihm =>
        intro v f hf
        have hstep : (fun i => xorFin (m + 1) (fun t => f t i)) =
                     xorVec (fun i => xorFin m (fun t => f t.castSucc i)) (f ⟨m, Nat.lt_succ_self m⟩) := rfl
        rw [hstep, dotMod2_xor_right, ihm v (fun t => f t.castSucc) (fun t => hf t.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]; rfl
    have horth : ∀ u, golayCode.C1.InCode u → ∀ x, golayCode.C2.InCode x → dotMod2 u x = false := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [dotMod2_comm]
      refine hdot_xorFin (golayCode.C2.encode b) (fun r i => a r && golayCode.C1.basis r i) (fun r => ?_)
      cases a r with
      | false =>
        unfold dotMod2; rw [xorFin_congr (g := fun _ => false) (fun i => by dsimp only; rw [Bool.false_and, Bool.and_false]), xorFin_false]
      | true =>
        rw [dotMod2_comm]
        refine hdot_xorFin (golayCode.C1.basis r) (fun t i => b t && golayCode.C2.basis t i) (fun t => ?_)
        cases b t with
        | false =>
          unfold dotMod2; rw [xorFin_congr (g := fun _ => false) (fun i => by dsimp only; rw [Bool.false_and, Bool.and_false]), xorFin_false]
        | true => exact horth_basis r t
    have hdot_even_wt : ∀ (u v : BinVec 23), dotMod2 u v = false → 2 ∣ wt (andVec u v) := by
      intro u v hdot
      have hgen : ∀ (m : Nat) (f : Fin m → Bool),
          (xorFin m f = false ↔ 2 ∣ sumFinNat m (fun i => bitNat (f i))) := by
        intro m; induction m with
        | zero => intro _; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
        | succ m ihm =>
          intro f; dsimp only [xorFin, sumFinNat]
          have ih := ihm (fun i => f i.castSucc)
          cases hx : xorFin m (fun i => f i.castSucc) with
          | false =>
            rcases ih.mp hx with ⟨q, hq⟩
            cases hf : f ⟨m, Nat.lt_succ_self m⟩ with
            | false =>
              dsimp only [bitNat] at hq ⊢
              simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ⟨fun _ => ⟨q, hq⟩, fun _ => trivial⟩
            | true =>
              dsimp only [bitNat] at hq ⊢
              simp only [Bool.false_xor, ↓reduceIte]
              exact ⟨fun h => (Bool.false_ne_true h.symm).elim, fun ⟨k, hk⟩ => by omega⟩
          | true =>
            have hnot : ¬ (2 ∣ sumFinNat m (fun i => bitNat (f i.castSucc))) := fun hd =>
              Bool.false_ne_true ((ih.mpr hd).symm.trans hx)
            have hodd : sumFinNat m (fun i => bitNat (f i.castSucc)) % 2 = 1 := by
              have hlt : sumFinNat m (fun i => bitNat (f i.castSucc)) % 2 < 2 := Nat.mod_lt _ (by omega)
              have hne : sumFinNat m (fun i => bitNat (f i.castSucc)) % 2 ≠ 0 := fun h0 =>
                hnot (Nat.dvd_of_mod_eq_zero h0)
              omega
            cases hf : f ⟨m, Nat.lt_succ_self m⟩ with
            | false =>
              dsimp only [bitNat] at hnot ⊢
              simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ⟨fun h => (Bool.false_ne_true h.symm).elim, fun hd => (hnot hd).elim⟩
            | true =>
              dsimp only [bitNat] at hodd ⊢
              simp only [Bool.true_xor, Bool.not_true, ↓reduceIte]
              exact ⟨fun _ => Nat.dvd_of_mod_eq_zero (by omega), fun _ => trivial⟩
      exact (hgen 23 (fun i => u i && v i)).mp hdot
    -- Step 2c: Every `x ∈ C_2` has `4 ∣ wt x` (since each basis vector has weight `8` or `12`, and `C_2` is self-orthogonal!)
    have hwt_xor_id : ∀ (a b : BinVec 23), wt (xorVec a b) + 2 * wt (andVec a b) = wt a + wt b := by
      intro a b; unfold wt xorVec andVec
      have hgen : ∀ (m : Nat) (u v : BinVec m),
          sumFinNat m (fun i => bitNat (xor (u i) (v i))) + 2 * sumFinNat m (fun i => bitNat (u i && v i)) =
          sumFinNat m (fun i => bitNat (u i)) + sumFinNat m (fun i => bitNat (v i)) := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro u v; dsimp only [sumFinNat]
          have h1 := ihm (fun i => u i.castSucc) (fun i => v i.castSucc)
          cases u ⟨m, Nat.lt_succ_self m⟩ <;> cases v ⟨m, Nat.lt_succ_self m⟩ <;>
          dsimp only [bitNat] at h1 ⊢ <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
          omega
      exact hgen 23 a b
    have hbasis_div4 : ∀ t : Fin 11, 4 ∣ wt (golayCode.C2.basis t) := by
      intro ⟨t, ht⟩
      change 4 ∣ wt (xorVec (shift23 golayGen (t + 1)) golayGen)
      match t, ht with
      | 0, _ => exact ⟨2, rfl⟩ | 1, _ => exact ⟨2, rfl⟩ | 2, _ => exact ⟨3, rfl⟩
      | 3, _ => exact ⟨2, rfl⟩ | 4, _ => exact ⟨2, rfl⟩ | 5, _ => exact ⟨2, rfl⟩
      | 6, _ => exact ⟨3, rfl⟩ | 7, _ => exact ⟨3, rfl⟩ | 8, _ => exact ⟨3, rfl⟩
      | 9, _ => exact ⟨3, rfl⟩ | 10, _ => exact ⟨3, rfl⟩ | _ + 11, ht => omega
    have hC2_div4 : ∀ x, golayCode.C2.InCode x → 4 ∣ wt x := by
      rintro _ ⟨b, rfl⟩
      have hgen : ∀ (m : Nat) (f : Fin m → BinVec 23),
          (∀ t, golayCode.C2.InCode (f t) ∧ 4 ∣ wt (f t)) →
          golayCode.C2.InCode (fun i => xorFin m (fun t => f t i)) ∧ 4 ∣ wt (fun i => xorFin m (fun t => f t i)) := by
        intro m; induction m with
        | zero => intro _ _; exact ⟨golayCode.C2.zero_inCode, ⟨0, by change wt (zeroVec 23) = 4 * 0; rw [wt_zero]⟩⟩
        | succ m ihm =>
          intro f hf
          rcases ihm (fun t => f t.castSucc) (fun t => hf t.castSucc) with ⟨hpre_in, ⟨q1, hq1⟩⟩
          rcases hf ⟨m, Nat.lt_succ_self m⟩ with ⟨hlast_in, ⟨q2, hq2⟩⟩
          have hstep : (fun i => xorFin (m + 1) (fun t => f t i)) =
                       xorVec (fun i => xorFin m (fun t => f t.castSucc i)) (f ⟨m, Nat.lt_succ_self m⟩) := rfl
          rw [hstep]
          refine ⟨golayCode.C2.xor_inCode hpre_in hlast_in, ?_⟩
          have h2 := hdot_even_wt _ _ (horth _ (golayCode.sub _ hpre_in) _ hlast_in)
          rcases h2 with ⟨q3, hq3⟩
          have hid := hwt_xor_id (fun i => xorFin m (fun t => f t.castSucc i)) (f ⟨m, Nat.lt_succ_self m⟩)
          exact ⟨q1 + q2 - q3, by omega⟩
      exact (hgen 11 (fun t i => b t && golayCode.C2.basis t i) (fun t => by
        cases b t with
        | false => exact ⟨golayCode.C2.zero_inCode, ⟨0, by change wt (zeroVec 23) = 4 * 0; rw [wt_zero]⟩⟩
        | true => exact ⟨golayCode.C2.basis_inCode t, hbasis_div4 t⟩)).2
    -- Step 2d: Apply Theorem 3b (`exact_uniform_rotation_divisibility`) at `p = 1`!
    have hpres_U : golayCode.Preserves qPhaseGrp αU :=
      (golayCode.exact_uniform_rotation_divisibility 1).mpr
        ⟨hC2_div4, fun u hu x hx => hdot_even_wt u x (horth u hu x hx)⟩
    -- Step 2e: Physical & logical non-dyadicity at `p = 0` (`2 • (1/4) = 1/2 ∉ ℤ` and `2 • (23/4) = 23/2 ∉ ℤ`)!
    have hnot_phys : ¬ IsDyadic qPhaseGrp 0 αU := fun hdy => by
      have h0 := hdy ⟨0, by omega⟩
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt 2 (qMk 1 4 (by omega))) at h0
      rw [qPhaseGrp_smulInt_qMk, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩; omega
    have hnot_log : ¬ golayCode.LogicalPhaseDyadic qPhaseGrp 0 αU := fun hlog => by
      have h1_in : golayCode.C1.InCode (oneVec 23) := by
        let mask1 : BinVec 12 := fun r =>
          (r.val == 0) || (r.val == 2) || (r.val == 4) || (r.val == 5) ||
          (r.val == 6) || (r.val == 10) || (r.val == 11)
        refine ⟨mask1, ?_⟩
        apply fin23_eq_of_all <;> rfl
      have h0 := hlog (oneVec 23) h1_in
      have hdot1 : qPhaseGrp.dotBin αU (oneVec 23) = qMk 23 4 (by omega) := by
        unfold PhaseGrp.dotBin PhaseGrp.dotInt
        have hgen : ∀ (r : Nat),
            qPhaseGrp.sum r (fun _ => qPhaseGrp.smulInt (bitInt true) (qMk 1 4 (by omega))) =
            qMk (r : Int) 4 (by omega) := by
          intro r; induction r with
          | zero => dsimp only [PhaseGrp.sum]; apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only; simp
          | succ r ihr =>
            dsimp only [PhaseGrp.sum]; rw [ihr]
            change qAdd (qMk (r : Int) 4 _) (qPhaseGrp.smulInt 1 (qMk 1 4 _)) = _
            rw [qPhaseGrp.smulInt_one]
            apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only; omega
        exact hgen 23
      rw [hdot1] at h0
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt 2 (qMk 23 4 (by omega))) at h0
      rw [qPhaseGrp_smulInt_qMk, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩; omega
    exact ⟨αU, hpres_U, hnot_phys, hnot_log⟩

/-! ## Section 3: Named Benchmark Instantiations (Steane, 3D Color, QRM(4), QRM(5), 2D Toric `L=3`) -/

/-- **Steane `[[7, 1, 3]]` (`qrmCode 3`):** `p_RK = 2 → p_EXACT = 1` (exact Clifford `S` ceiling). -/
theorem steane7_exact_p1 :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin 7 → G), (qrmCode 3).Preserves P α → IsDyadic P 1 α) ∧
    (∃ αU : Fin 7 → QVal, (qrmCode 3).Preserves qPhaseGrp αU ∧ ¬ IsDyadic qPhaseGrp 0 αU ∧
      ¬ (qrmCode 3).LogicalPhaseDyadic qPhaseGrp 0 αU) :=
  qrmCode_sharp_exact 3 (by omega)

/-- **3D Color `[[8, 3, 2]]` (`rmCode 3`):** `p_EXACT = 2` (exact `CCZ` witness at `p = 2 = k_1 - 2`). -/
theorem color8_exact_p2 :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin 8 → G), (rmCode 3).Preserves P α →
      ∃ α' : Fin 8 → G, (rmCode 3).SameLogicalAction P α α' ∧ IsDyadic P 2 α') ∧
    (∃ αs : Fin 8 → QVal, (rmCode 3).Preserves qPhaseGrp αs ∧ ¬ IsDyadic qPhaseGrp 1 αs ∧
      ¬ (rmCode 3).InLattice (fun i => if i = ⟨0, by omega⟩ then ((2 ^ 2 : Nat) : Int) else 0) ∧
      ∃ u, (rmCode 3).C1.InCode u ∧ ¬ qPhaseGrp.IsIntVal (qPhaseGrp.dotBin αs u)) :=
  rmCode_sharp_exact 3 (by omega)

/-- **QRM(4) `[[15, 1, 3]]` (`qrmCode 4`):** `p_RK = 3 → p_EXACT = 2` (exact `T` ceiling). -/
theorem qrm15_exact_p2 :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin 15 → G), (qrmCode 4).Preserves P α → IsDyadic P 2 α) ∧
    (∃ αU : Fin 15 → QVal, (qrmCode 4).Preserves qPhaseGrp αU ∧ ¬ IsDyadic qPhaseGrp 1 αU ∧
      ¬ (qrmCode 4).LogicalPhaseDyadic qPhaseGrp 1 αU) :=
  qrmCode_sharp_exact 4 (by omega)

/-- **QRM(5) `[[31, 1, 3]]` (`qrmCode 5`):** `p_RK = 4 → p_EXACT = 3` (exact `√T` ceiling). -/
theorem qrm31_exact_p3 :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin 31 → G), (qrmCode 5).Preserves P α → IsDyadic P 3 α) ∧
    (∃ αU : Fin 31 → QVal, (qrmCode 5).Preserves qPhaseGrp αU ∧ ¬ IsDyadic qPhaseGrp 2 αU ∧
      ¬ (qrmCode 5).LogicalPhaseDyadic qPhaseGrp 2 αU) :=
  qrmCode_sharp_exact 5 (by omega)

/-- **2D Toric `L = 3` `[[18, 2, 3]]`:** `p_RK = 8 → p = 0` (Pauli-only). -/
theorem toric18_pauli_only {G : Type} (P : PhaseGrp G) {k1 k2 : Nat} (Q : CSSCode (2 * (3 * 3)) k1 k2)
    (hstars : ∀ r c : Nat, Q.C2.InCode (toricStar 3 r c))
    {α : Fin (2 * (3 * 3)) → G} (hpres : Q.Preserves P α) : IsDyadic P 0 α :=
  toric_stars_pauli_only P 3 (by omega) Q hstars hpres

end CSSDyadicGates
