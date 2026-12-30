import CSSDyadicGates.DistanceShortening

/-!
# Infinite Exact-Sharpness Families (`d_Z = 2`, `d_Z = 3`) and All-`L ≥ 3` 2D Toric Pauli-Only No-Go (`SharpnessFamilies`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats).

Proves **Theorem 5** (plus the infinite all-`L ≥ 3` 2D Toric qLDPC theorem) parametrically
for ALL sizes simultaneously (not just finite instances!):
1. **Infinite `d_Z = 2` Exact-Sharpness Family (`rmCode m` = `[[2^m, m, 2]]`, `∀ m ≥ 2`):**
   - `C_2 = ⟨1⟩` (`k_2 = 1`), `C_1 = RM(1, m)` (`k_1 = m + 1`), `d_Z ≥ 2`, `C_1.DualDistGe 3`.
   - **Upper bound:** EVERY preserving `α` satisfies `IsDyadic P (m - 1) α` (`p ≤ k_1 - 2`).
   - **Exact Sharpness Witness (`rmCode_sharp_witness`):**
     `α*(x) = (-1)^{popcount(x)} / 2^m` preserves `rmCode m` (realizing logical multi-controlled-`Z`
     `C^{m-1}Z` at Clifford-hierarchy level `m`: `[[4,2,2]]` `CZ`, `[[8,3,2]]` `CCZ`, `[[16,4,2]]` `CCCZ`, ...)
     while **`¬ IsDyadic qPhaseGrp (m - 2) α*`** (hence `¬ (2^(m-1) • e_j ∈ Λ)`), proving
     Reddy–Kashyap's `d_Z = 2` bound `p = k_1 - 2` is exact for every `m ≥ 2` (cf. Camps-Moreno et al. `2601.21514v2` Ex. III.6/III.8).
2. **Infinite `d_Z = 3` Exact-Sharpness Family (`qrmCode m` = `[[2^m - 1, 1, 3]]`, `∀ m ≥ 3`):**
   - `C_2 = Simplex(m)` (`k_2 = m`), `C_1 = Simplex(m) ⊕ ⟨1⟩` (`k_1 = m + 1`), `C_2.DualDistGe 3`, `d_Z ≥ 3`.
   - **Upper bound (from our Theorem 2b):** EVERY preserving `α` satisfies `IsDyadic P (m - 2) α`
     (`p ≤ k_2 - 2`, strictly improving Reddy–Kashyap's `k_1 - 2 = m - 1` for every `m ≥ 3`!).
   - **Exact Physical & Logical Sharpness Witness (`qrmCode_sharp_witness`):**
     Uniform `α_U(i) = 1 / 2^(m-1)` (`R_Z(π / 2^(m-2))^{⊗ (2^m - 1)}`: Steane `[[7,1,3]]` `S^†`,
     `[[15,1,3]]` `T^†`, `[[31,1,3]]` `√T^†`, ...) preserves `qrmCode m` via Theorem 3b while
     **`¬ IsDyadic qPhaseGrp (m - 3) α_U`** AND **`¬ LogicalPhaseDyadic qPhaseGrp (m - 3) α_U`**,
     proving our `d_Z ≥ 3` bound `p ≤ k_2 - 2` is exact both physically and logically for every `m ≥ 3`!
3. **Infinite All-`L ≥ 3` 2D Toric Code Pauli-Only No-Go (`toric_stars_pauli_only`):**
   - For **EVERY `L ≥ 3`**, the `[[2 L^2, 2, L]]` 2D Toric CSS code satisfies `r_j = 1` on every qubit
     (intersecting two adjacent stars isolates every edge!), so by Theorem 4a EVERY preserving
     transversal `Z`-rotation `α : Fin (2 * (L * L)) → G` satisfies **`IsDyadic P 0 α`**
     (`θ ∈ π ℤ^{2 L^2}`, **Pauli `Z` ONLY** — reducing Reddy–Kashyap's `p = L^2 - 1 → ∞` to exact `0`!).
-/

namespace CSSDyadicGates

open CSSCode

/-! ## Binary Coordinate Extraction & Popcount Parity on `Fin (2 ^ m)` -/

/-- Bit `t` of natural number `x`. -/
def natBit (x t : Nat) : Bool := (x / 2 ^ t) % 2 == 1

/-- Parity of the `m` low bits of `x` (`popcount(x mod 2^m) mod 2`). -/
def popParity : (m : Nat) → Nat → Bool
  | 0, _ => false
  | m + 1, x => xor (popParity m x) (natBit x m)

/-- Encode a binary vector `a : BinVec m` as an integer in `[0, 2^m)`. -/
def vecToNat : (m : Nat) → BinVec m → Nat
  | 0, _ => 0
  | m + 1, a => vecToNat m (fun t => a t.castSucc) + (if a ⟨m, Nat.lt_succ_self m⟩ then 2 ^ m else 0)

theorem vecToNat_lt : ∀ (m : Nat) (a : BinVec m), vecToNat m a < 2 ^ m
  | 0, _ => Nat.zero_lt_one
  | m + 1, a => by
    dsimp only [vecToNat]
    have ih := vecToNat_lt m (fun t => a t.castSucc)
    rw [Nat.pow_succ]
    cases a ⟨m, Nat.lt_succ_self m⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem natBit_vecToNat : ∀ (m : Nat) (a : BinVec m) (t : Fin m),
    natBit (vecToNat m a) t.val = a t := by
  intro m; induction m with
  | zero => intro _ t; exact Fin.elim0 t
  | succ m ih =>
    intro a t
    dsimp only [vecToNat]
    let lo := vecToNat m (fun s => a s.castSucc)
    have hlo_lt : lo < 2 ^ m := vecToNat_lt m _
    by_cases htm : t.val < m
    · -- `t.val < m`: adding `0` or `2^m` does not change bit `t` since `2^(t+1) ∣ 2^m`!
      have ht_le : t.val + 1 ≤ m := htm
      have hpow_div : 2 ^ m = 2 ^ t.val * (2 * 2 ^ (m - t.val - 1)) := by
        have : m = t.val + (1 + (m - t.val - 1)) := by omega
        conv => lhs; rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have hlo_eq := ih (fun s => a s.castSucc) ⟨t.val, htm⟩
      have hcast : (⟨t.val, htm⟩ : Fin m).castSucc = t := Fin.ext rfl
      rw [hcast] at hlo_eq
      cases hb : a ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hlo_eq
      | true =>
        simp only [↓reduceIte]
        unfold natBit at hlo_eq ⊢
        rw [hpow_div, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
        rw [Nat.add_mul_mod_self_left]
        exact hlo_eq
    · have hteq : t.val = m := by have := t.isLt; omega
      have hteq' : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hteq
      rw [hteq']; dsimp only; unfold natBit
      cases hb : a ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlo_lt]; rfl
      | true =>
        simp only [↓reduceIte]
        have h1 : (lo + 2 ^ m) / 2 ^ m = 1 := by
          have : lo + 2 ^ m = lo + 1 * 2 ^ m := by omega
          rw [this, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlo_lt]
        rw [h1]; rfl

/-- Inverse map: extract the `m`-bit binary vector of `x < 2^m`. -/
def natToVec (m x : Nat) : BinVec m := fun t => natBit x t.val

theorem vecToNat_natToVec : ∀ (m x : Nat), x < 2 ^ m → vecToNat m (natToVec m x) = x := by
  intro m; induction m with
  | zero => intro x hx; rw [Nat.pow_zero] at hx; dsimp only [vecToNat]; omega
  | succ m ih =>
    intro x hx
    dsimp only [vecToNat, natToVec]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hlt : x < 2 ^ m
    · have hbit : natBit x m = false := by unfold natBit; rw [Nat.div_eq_of_lt hlt]; rfl
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih x hlt
    · have hsub_lt : x - 2 ^ m < 2 ^ m := by omega
      have hdiv : x / 2 ^ m = 1 := by
        have hx_eq : x = (x - 2 ^ m) + 1 * 2 ^ m := by omega
        rw [hx_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hsub_lt]
      have hbit : natBit x m = true := by unfold natBit; rw [hdiv]; rfl
      simp only [hbit, ↓reduceIte]
      have hpre : (fun t : Fin m => natBit x t.castSucc.val) = natToVec m (x - 2 ^ m) := funext fun t => by
        dsimp only [natToVec]
        rw [Fin.val_castSucc]
        have ht_lt : t.val < m := t.isLt
        have hpow_div : 2 ^ m = 2 ^ t.val * (2 * 2 ^ (m - t.val - 1)) := by
          have : m = t.val + (1 + (m - t.val - 1)) := by omega
          conv => lhs; rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hx_eq : x = (x - 2 ^ m) + 2 ^ m := by omega
        unfold natBit
        conv => lhs; rw [hx_eq, hpow_div, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left, ← hpow_div]
      rw [hpre, ih (x - 2 ^ m) hsub_lt]; omega

theorem popParity_vecToNat : ∀ (m : Nat) (a : BinVec m),
    popParity m (vecToNat m a) = xorFin m a := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro a; dsimp only [popParity, xorFin]
    rw [natBit_vecToNat (m + 1) a ⟨m, Nat.lt_succ_self m⟩]
    congr 1
    have hpre : popParity m (vecToNat (m + 1) a) = popParity m (vecToNat m (fun t => a t.castSucc)) := by
      have hgen : ∀ (r : Nat) (x y : Nat), (∀ t < r, natBit x t = natBit y t) → popParity r x = popParity r y := by
        intro r; induction r with
        | zero => intro _ _ _; rfl
        | succ r ihr =>
          intro x y hxy; dsimp only [popParity]
          rw [ihr x y (fun t ht => hxy t (by omega)), hxy r (Nat.lt_succ_self r)]
      apply hgen m; intro t ht
      rw [natBit_vecToNat (m + 1) a ⟨t, by omega⟩, natBit_vecToNat m (fun s => a s.castSucc) ⟨t, ht⟩]; rfl
    rw [hpre, ih]

/-- Bijection identity: summing `f : Fin (2 ^ m) → Int` equals `sumBin m (fun a => f ⟨vecToNat m a, vecToNat_lt m a⟩)`! -/
theorem sumFinInt_pow2_eq_sumBin :
    ∀ (m : Nat) (f : Fin (2 ^ m) → Int),
      sumFinInt (2 ^ m) f = sumBin m (fun a => f ⟨vecToNat m a, vecToNat_lt m a⟩) := by
  intro m; induction m with
  | zero =>
    intro f
    change sumFinInt 0 (fun i => f i.castSucc) + f ⟨0, Nat.zero_lt_one⟩ = f ⟨0, Nat.zero_lt_one⟩
    dsimp only [sumFinInt]; omega
  | succ m ih =>
    intro f; dsimp only [sumBin]
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → Int),
        sumFinInt (a + b) g =
        sumFinInt a (fun i => g ⟨i.val, by have := i.isLt; omega⟩) +
        sumFinInt b (fun j => g ⟨a + j.val, by have := j.isLt; omega⟩) := by
      intro a b; induction b with
      | zero =>
        intro g
        have heq : sumFinInt (a + 0) g = sumFinInt a (fun i => g ⟨i.val, by have := i.isLt; omega⟩) :=
          sumFinInt_congr fun _ => rfl
        rw [heq]; dsimp only [sumFinInt]; omega
      | succ b ihb =>
        intro g
        have h1 : sumFinInt (a + b) (fun i => g i.castSucc) =
                  sumFinInt a (fun i => g ⟨i.val, by have := i.isLt; omega⟩) +
                  sumFinInt b (fun j => g ⟨a + j.val, by have := j.isLt; omega⟩) :=
          ihb (fun i => g i.castSucc)
        change sumFinInt (a + b) (fun i => g i.castSucc) + g ⟨a + b, by omega⟩ =
               sumFinInt a (fun i => g ⟨i.val, by have := i.isLt; omega⟩) +
               (sumFinInt b (fun j => g ⟨a + j.val, by have := j.isLt; omega⟩) + g ⟨a + b, by omega⟩)
        rw [h1]; omega
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (g1 : Fin n1 → Int) (g2 : Fin n2 → Int),
        (∀ t (h1 : t < n1) (h2 : t < n2), g1 ⟨t, h1⟩ = g2 ⟨t, h2⟩) →
        sumFinInt n1 g1 = sumFinInt n2 g2 := by
      intro n1 n2 he; subst he; intro g1 g2 hg; exact sumFinInt_congr fun i => hg i.val i.isLt i.isLt
    rw [hcast (2 ^ (m + 1)) (2 ^ m + 2 ^ m) hpow f (fun i => f ⟨i.val, by omega⟩) (fun _ _ _ => rfl), hsplit]
    rw [ih (fun i => f ⟨i.val, by have := i.isLt; omega⟩), ih (fun j => f ⟨2 ^ m + j.val, by have := j.isLt; omega⟩)]
    congr 1
    · apply sumBin_congr; intro a; congr 1; apply Fin.ext
      dsimp only [vecToNat]; rw [snocBool_last]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hpre : (fun t : Fin m => snocBool a false t.castSucc) = a := funext fun t => snocBool_castSucc a false t
      rw [hpre]
    · apply sumBin_congr; intro a; congr 1; apply Fin.ext
      dsimp only [vecToNat]; rw [snocBool_last]; simp only [↓reduceIte]
      have hpre : (fun t : Fin m => snocBool a true t.castSucc) = a := funext fun t => snocBool_castSucc a true t
      rw [hpre]; omega

/-! ## Family 1: Infinite `d_Z = 2` Exact-Sharpness Family `rmCode m` (`[[2^m, m, 2]]`, `∀ m ≥ 2`) -/

/-- `[[2^m, m, 2]]` CSS code: `C_2 = ⟨1⟩` (`k_2 = 1`), `C_1 = RM(1, m)` (`k_1 = m + 1`). -/
def rmCode (m : Nat) : CSSCode (2 ^ m) (m + 1) 1 where
  C1 := {
    basis := fun r i =>
      if h : r.val < m then natBit i.val r.val else true
  }
  C2 := {
    basis := fun _ _ => true
  }
  sub := by
    rintro _ ⟨a, rfl⟩
    refine ⟨fun r => if r.val < m then false else a ⟨0, Nat.zero_lt_one⟩, ?_⟩
    funext i; unfold BinCode.encode
    dsimp only [xorFin]
    have hz : xorFin m (fun r : Fin m => (if r.castSucc.val < m then false else a ⟨0, Nat.zero_lt_one⟩) &&
        (if h : r.castSucc.val < m then natBit i.val r.castSucc.val else true)) = false := by
      rw [xorFin_congr (g := fun _ => false) (fun r => by
        have hr : r.castSucc.val < m := r.isLt; simp only [hr, ↓reduceIte, Bool.false_and]), xorFin_false]
    rw [hz]; simp only [Nat.lt_irrefl, ↓reduceIte, ↓reduceDIte, Bool.false_xor, Bool.and_true]

theorem rmCode_dZ_ge_2 (m : Nat) : (rmCode m).DZGe 2 := by
  intro z hznz hzC2 _
  have hwt_pos : 0 < wt z := wt_pos_of_ne_zero hznz
  have hnot1 : wt z ≠ 1 := fun h1 => by
    -- A weight-1 vector `z = unitVec j` has `dotMod2 z oneVec = true`, contradicting `hzC2`!
    have hex : ∃ j : Fin (2 ^ m), z j = true := by
      by_cases h : ∃ j, z j = true
      · exact h
      · exfalso; apply hznz; funext j; cases hj : z j with | false => rfl | true => exact absurd ⟨j, hj⟩ h
    rcases hex with ⟨j, hj⟩
    have hzeq : z = unitVec j := funext fun i => by
      unfold unitVec
      by_cases hij : i = j
      · subst hij; rw [hj, beq_self_eq_true]
      · rw [beq_false_of_ne hij]
        cases hi : z i with
        | false => rfl
        | true => exfalso; have := wt_ge_two hij hi hj; omega
    have hdot := hzC2 (oneVec (2 ^ m)) ⟨fun _ => true, by
      funext i; unfold BinCode.encode; dsimp only [rmCode, xorFin]; rfl⟩
    rw [hzeq, dotMod2_unit_left] at hdot
    exact Bool.false_ne_true hdot.symm
  omega

/-- **Theorem 5a (Exact `d_Z = 2` Sharpness for EVERY `m ≥ 2`, `rmCode_sharp_exact`):**
For EVERY `m ≥ 2`, the `[[2^m, m, 2]]` code `rmCode m` (`k_1 = m + 1`, `d_Z ≥ 2`) satisfies:
1. **Upper Bound:** EVERY preserving `α : Fin (2^m) → G` admits `α'` with `SameLogicalAction`
   and `IsDyadic P (m - 1) α'` (`p ≤ k_1 - 2`);
2. **Exact Lower Bound Witness:** `α*(i) = (-1)^{popParity m i} / 2^m` (`θ_i = ± π / 2^{m-1}`)
   **PRESERVES `rmCode m`**, is **LOGICALLY NONTRIVIAL** (puts phase `-1` on the single logical
   coset `x_0 ⊕ ... ⊕ x_{m-1}` — logical `C^{m-1}Z`!), AND satisfies **`¬ IsDyadic qPhaseGrp (m - 2) α*`**
   (hence **`¬ (2^(m-1) • e_0 ∈ Λ(RM(1, m), ⟨1⟩))`**)! -/
theorem rmCode_sharp_exact (m : Nat) (hm : 2 ≤ m) :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin (2 ^ m) → G),
      (rmCode m).Preserves P α →
      ∃ α' : Fin (2 ^ m) → G, (rmCode m).SameLogicalAction P α α' ∧ IsDyadic P (m - 1) α') ∧
    (∃ αs : Fin (2 ^ m) → QVal,
      (rmCode m).Preserves qPhaseGrp αs ∧
      ¬ IsDyadic qPhaseGrp (m - 2) αs ∧
      ¬ (rmCode m).InLattice (fun i => if i = ⟨0, Nat.pow_pos (by omega)⟩ then ((2 ^ (m - 1) : Nat) : Int) else 0) ∧
      ∃ u, (rmCode m).C1.InCode u ∧ ¬ qPhaseGrp.IsIntVal (qPhaseGrp.dotBin αs u)) := by
  have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  constructor
  · intro G P α hpres
    rcases (rmCode m).dyadic_of_dZ_ge_2_RK P (rmCode_dZ_ge_2 m) (by omega) hpres with ⟨⟨α', hsame, hdy⟩, _⟩
    have heq : (m + 1) - 2 = m - 1 := by omega
    rw [heq] at hdy
    exact ⟨α', hsame, hdy⟩
  · let αs : Fin (2 ^ m) → QVal := fun i => qMk (signBool (popParity m i.val)) (2 ^ m) hpow_pos
    have hdot_αs : ∀ v : BinVec (2 ^ m),
        qPhaseGrp.dotBin αs v =
        qMk (sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * bitInt (v i))) (2 ^ m) hpow_pos := fun v => by
      unfold PhaseGrp.dotBin PhaseGrp.dotInt
      have hgen : ∀ (r : Nat) (f : Fin r → Int) (g : Fin r → Bool),
          qPhaseGrp.sum r (fun i => qPhaseGrp.smulInt (bitInt (g i)) (qMk (f i) (2 ^ m) hpow_pos)) =
          qMk (sumFinInt r (fun i => f i * bitInt (g i))) (2 ^ m) hpow_pos := by
        intro r; induction r with
        | zero =>
          intro _ _; dsimp only [PhaseGrp.sum, sumFinInt]
          apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only; simp
        | succ r ihr =>
          intro f g; dsimp only [PhaseGrp.sum, sumFinInt]
          rw [ihr (fun i => f i.castSucc) (fun i => g i.castSucc), qPhaseGrp_smulInt_qMk]
          apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only
          rw [Int.natCast_mul, Int.add_mul, Int.add_mul, Int.mul_comm (bitInt (g ⟨r, Nat.lt_succ_self r⟩))]
          have h1 : sumFinInt r (fun i => f i.castSucc * bitInt (g i.castSucc)) * ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) =
                    sumFinInt r (fun i => f i.castSucc * bitInt (g i.castSucc)) * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by ac_rfl
          have h2 : f ⟨r, Nat.lt_succ_self r⟩ * bitInt (g ⟨r, Nat.lt_succ_self r⟩) * ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) =
                    f ⟨r, Nat.lt_succ_self r⟩ * bitInt (g ⟨r, Nat.lt_succ_self r⟩) * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by ac_rfl
          rw [h1, h2]
      exact hgen (2 ^ m) (fun i => signBool (popParity m i.val)) v
    -- Helper: for ANY `u ∈ C_1 = RM(1, m)`, `∑_{i < 2^m} signBool(popParity m i) * signBool(u i) ∈ (2^m) ℤ`!
    have hwalsh_div : ∀ (b : BinVec (m + 1)),
        ((2 ^ m : Nat) : Int) ∣ sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * signBool ((rmCode m).C1.encode b i)) := by
      intro b
      rw [sumFinInt_pow2_eq_sumBin m]
      let cPre : BinVec m := fun t => b t.castSucc
      let c0 : Bool := b ⟨m, Nat.lt_succ_self m⟩
      have hterm : ∀ a : BinVec m,
          signBool (popParity m (vecToNat m a)) * signBool ((rmCode m).C1.encode b ⟨vecToNat m a, vecToNat_lt m a⟩) =
          signBool c0 * signBool (xorFin m (fun t => xor (a t) (cPre t && a t))) := fun a => by
        rw [popParity_vecToNat m a]
        have henc : (rmCode m).C1.encode b ⟨vecToNat m a, vecToNat_lt m a⟩ =
            xor (xorFin m (fun t => cPre t && a t)) c0 := by
          unfold BinCode.encode; dsimp only [xorFin, rmCode, cPre, c0]
          simp only [Nat.lt_irrefl, ↓reduceDIte, Bool.and_true]
          congr 1; apply xorFin_congr; intro t
          have ht : t.castSucc.val < m := t.isLt
          simp only [ht, ↓reduceDIte]
          rw [Fin.val_castSucc, natBit_vecToNat m a t]
        rw [henc, signBool_xor]
        have hre : signBool (xorFin m a) * (signBool (xorFin m (fun t => cPre t && a t)) * signBool c0) =
                   signBool c0 * (signBool (xorFin m a) * signBool (xorFin m (fun t => cPre t && a t))) := by ac_rfl
        rw [hre, ← signBool_xor, ← xorFin_xor]
      rw [sumBin_congr hterm, sumBin_mul_left]
      let L : BinVec m → Bool := fun a => xorFin m (fun t => xor (a t) (cPre t && a t))
      have hL_lin : ∀ a1 a2 : BinVec m, L (xorVec a1 a2) = xor (L a1) (L a2) := fun a1 a2 => by
        dsimp only [L]; rw [← xorFin_xor]; apply xorFin_congr; intro t; unfold xorVec
        cases cPre t <;> cases a1 t <;> cases a2 t <;> rfl
      by_cases hall_true : ∀ t : Fin m, cPre t = true
      · have hL0 : ∀ a : BinVec m, L a = false := fun a => by
          dsimp only [L]
          rw [xorFin_congr (g := fun _ => false) (fun t => by rw [hall_true t]; cases a t <;> rfl), xorFin_false]
        rw [sumBin_sign_linear_zero L hL0]
        exact ⟨signBool c0, by ac_rfl⟩
      · have hex_f : ∃ t0 : Fin m, cPre t0 = false := by
          by_cases h : ∃ t0 : Fin m, cPre t0 = false
          · exact h
          · exfalso; apply hall_true; intro t; cases ht : cPre t with | true => rfl | false => exact absurd ⟨t, ht⟩ h
        rcases hex_f with ⟨t0, ht0⟩
        have hnz : ∃ s : BinVec m, L s = true := by
          refine ⟨unitVec t0, ?_⟩
          dsimp only [L]
          rw [xorFin_congr (g := fun t => if t = t0 then true else false) (fun t => by
            unfold unitVec
            by_cases htt : t = t0
            · subst htt; rw [ht0, beq_self_eq_true]; simp only [↓reduceIte]; rfl
            · rw [beq_false_of_ne htt]; simp [htt]), xorFin_ite_eq]
        rw [sumBin_sign_linear_nonzero L hL_lin hnz, Int.mul_zero]
        exact ⟨0, by omega⟩
    -- 1. Prove `αs` preserves `rmCode m`!
    have hpres_αs : (rmCode m).Preserves qPhaseGrp αs := by
      rintro _ ⟨b, rfl⟩ _ ⟨a2, rfl⟩
      cases ha2 : a2 ⟨0, Nat.zero_lt_one⟩ with
      | false =>
        have hx0 : (rmCode m).C2.encode a2 = zeroVec (2 ^ m) := funext fun i => by
          unfold BinCode.encode; dsimp only [xorFin, rmCode]; rw [ha2]; rfl
        rw [hx0, xorVec_zero_right]
        change qPhaseGrp.IsIntVal (qPhaseGrp.add (qPhaseGrp.dotBin αs ((rmCode m).C1.encode b))
                                                (qPhaseGrp.neg (qPhaseGrp.dotBin αs ((rmCode m).C1.encode b))))
        rw [qPhaseGrp.add_neg]; exact qPhaseGrp.isIntVal_zero
      | true =>
        have hx1 : (rmCode m).C2.encode a2 = oneVec (2 ^ m) := funext fun i => by
          unfold BinCode.encode; dsimp only [xorFin, rmCode, oneVec]; rw [ha2]; rfl
        rw [hx1, hdot_αs, hdot_αs]
        have hsub : qPhaseGrp.sub
            (qMk (sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * bitInt (xorVec ((rmCode m).C1.encode b) (oneVec (2 ^ m)) i))) (2 ^ m) hpow_pos)
            (qMk (sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * bitInt ((rmCode m).C1.encode b i))) (2 ^ m) hpow_pos) =
            qMk (sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * signBool ((rmCode m).C1.encode b i))) (2 ^ m) hpow_pos := by
          have hdiff : sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * bitInt (xorVec ((rmCode m).C1.encode b) (oneVec (2 ^ m)) i)) -
                       sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * bitInt ((rmCode m).C1.encode b i)) =
                       sumFinInt (2 ^ m) (fun i => signBool (popParity m i.val) * signBool ((rmCode m).C1.encode b i)) := by
            have hsub_sum : ∀ (r : Nat) (f g : Fin r → Int), sumFinInt r f - sumFinInt r g = sumFinInt r (fun i => f i - g i) := by
              intro r f g; induction r with | zero => rfl | succ r ihr => dsimp only [sumFinInt]; rw [← ihr]; omega
            rw [hsub_sum]
            apply sumFinInt_congr; intro i; unfold xorVec oneVec
            cases popParity m i.val <;> cases (rmCode m).C1.encode b i <;> rfl
          apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only
          rw [Int.natCast_mul, Int.neg_mul, ← hdiff]
          rw [← Int.sub_eq_add_neg, ← Int.sub_mul]; ac_rfl
        rw [hsub, qMk_isIntVal_iff]
        exact hwalsh_div b
    -- 2. Prove `¬ IsDyadic qPhaseGrp (m - 2) αs` (at `j = 0`, `αs 0 = 1 / 2^m`, so `2^(m-1) • αs 0 = 1/2 ∉ ℤ`)!
    have hnot_dy : ¬ IsDyadic qPhaseGrp (m - 2) αs := fun hdy => by
      have h0 := hdy ⟨0, hpow_pos⟩
      have heq_m : m - 2 + 1 = m - 1 := by omega
      rw [heq_m] at h0
      have hpop0 : ∀ r, popParity r 0 = false := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => dsimp only [popParity]; rw [ihr]; unfold natBit; rw [Nat.zero_div]; rfl
      have hα0 : αs ⟨0, hpow_pos⟩ = qMk 1 (2 ^ m) hpow_pos := by dsimp only [αs]; rw [hpop0 m]; rfl
      rw [hα0] at h0
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt ((2 ^ (m - 1) : Nat) : Int) (qMk 1 (2 ^ m) hpow_pos)) at h0
      rw [qPhaseGrp_smulInt_qMk, Int.mul_one, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩
      have h2m : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm_eq, Nat.pow_succ, Int.natCast_mul]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [h2]; ac_rfl
      rw [h2m] at hq
      have hpos1 : (0 : Int) < ((2 ^ (m - 1) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have h2q : (2 : Int) * q = 1 := by
        have : ((2 ^ (m - 1) : Nat) : Int) * (2 * q) = ((2 ^ (m - 1) : Nat) : Int) * 1 := by
          calc ((2 ^ (m - 1) : Nat) : Int) * (2 * q)
              = 2 * ((2 ^ (m - 1) : Nat) : Int) * q := by ac_rfl
            _ = ((2 ^ (m - 1) : Nat) : Int) := hq.symm
            _ = ((2 ^ (m - 1) : Nat) : Int) * 1 := (Int.mul_one _).symm
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    -- 3. Deduce `¬ (2^(m-1) • e_0 ∈ Λ)` from exact duality!
    have hnot_lat : ¬ (rmCode m).InLattice (fun i => if i = ⟨0, hpow_pos⟩ then ((2 ^ (m - 1) : Nat) : Int) else 0) := fun hlat => by
      have h0 := (rmCode m).dyadic_at_of_pow2_unit qPhaseGrp hpres_αs ⟨0, hpow_pos⟩ (m - 1) hlat
      have hpop0 : ∀ r, popParity r 0 = false := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => dsimp only [popParity]; rw [ihr]; unfold natBit; rw [Nat.zero_div]; rfl
      have hα0 : αs ⟨0, hpow_pos⟩ = qMk 1 (2 ^ m) hpow_pos := by dsimp only [αs]; rw [hpop0 m]; rfl
      rw [hα0] at h0
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt ((2 ^ (m - 1) : Nat) : Int) (qMk 1 (2 ^ m) hpow_pos)) at h0
      rw [qPhaseGrp_smulInt_qMk, Int.mul_one, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩
      have h2m : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm_eq, Nat.pow_succ, Int.natCast_mul]
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [h2]; ac_rfl
      rw [h2m] at hq
      have hpos1 : (0 : Int) < ((2 ^ (m - 1) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have h2q : (2 : Int) * q = 1 := by
        have : ((2 ^ (m - 1) : Nat) : Int) * (2 * q) = ((2 ^ (m - 1) : Nat) : Int) * 1 := by
          calc ((2 ^ (m - 1) : Nat) : Int) * (2 * q)
              = 2 * ((2 ^ (m - 1) : Nat) : Int) * q := by ac_rfl
            _ = ((2 ^ (m - 1) : Nat) : Int) := hq.symm
            _ = ((2 ^ (m - 1) : Nat) : Int) * 1 := (Int.mul_one _).symm
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    -- 4. Prove logical nontriviality: on `u* := x_0 ⊕ ... ⊕ x_{m-1} ∈ RM(1, m)`, `αs · u* = -1/2 ∉ ℤ`!
    have hlog_nontriv : ∃ u, (rmCode m).C1.InCode u ∧ ¬ qPhaseGrp.IsIntVal (qPhaseGrp.dotBin αs u) := by
      let bStar : BinVec (m + 1) := fun r => r.val < m
      refine ⟨(rmCode m).C1.encode bStar, ⟨bStar, rfl⟩, fun hint => ?_⟩
      rw [hdot_αs, qMk_isIntVal_iff] at hint
      rw [sumFinInt_pow2_eq_sumBin m] at hint
      have hval : sumBin m (fun a => signBool (popParity m (vecToNat m a)) *
            bitInt ((rmCode m).C1.encode bStar ⟨vecToNat m a, vecToNat_lt m a⟩)) =
          -((2 ^ (m - 1) : Nat) : Int) := by
        have h2 : 2 * sumBin m (fun a => signBool (popParity m (vecToNat m a)) *
              bitInt ((rmCode m).C1.encode bStar ⟨vecToNat m a, vecToNat_lt m a⟩)) =
            -((2 ^ m : Nat) : Int) := by
          rw [← sumBin_mul_left 2]
          have hpt : ∀ a : BinVec m,
              2 * (signBool (popParity m (vecToNat m a)) * bitInt ((rmCode m).C1.encode bStar ⟨vecToNat m a, vecToNat_lt m a⟩)) =
              signBool (xorFin m a) - 1 := fun a => by
            rw [popParity_vecToNat m a]
            have henc : (rmCode m).C1.encode bStar ⟨vecToNat m a, vecToNat_lt m a⟩ = xorFin m a := by
              unfold BinCode.encode; dsimp only [xorFin, rmCode, bStar]
              simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]
              apply xorFin_congr; intro t
              have ht : t.castSucc.val < m := t.isLt
              simp only [ht, decide_true, Bool.true_and, ↓reduceDIte]
              rw [Fin.val_castSucc, natBit_vecToNat m a t]
            rw [henc]; cases xorFin m a <;> rfl
          rw [sumBin_congr hpt, sumBin_sub, sumBin_const]
          have hlin : ∀ a1 a2 : BinVec m, xorFin m (xorVec a1 a2) = xor (xorFin m a1) (xorFin m a2) := fun a1 a2 => xorFin_xor a1 a2
          have hnz : ∃ s : BinVec m, xorFin m s = true :=
            ⟨unitVec ⟨0, by omega⟩, by
              rw [xorFin_congr (g := fun t => if t = ⟨0, by omega⟩ then true else false) (fun t => by
                unfold unitVec; by_cases h : t = ⟨0, by omega⟩; subst h; simp; simp [beq_false_of_ne h, h]), xorFin_ite_eq]⟩
          rw [sumBin_sign_linear_nonzero (xorFin m) hlin hnz]; omega
        have h2m : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv => lhs; rw [hm_eq, Nat.pow_succ, Int.natCast_mul]
          have h2c : ((2 : Nat) : Int) = 2 := rfl
          rw [h2c]; ac_rfl
        omega
      rw [hval] at hint
      rcases hint with ⟨q, hq⟩
      have h2m : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm_eq, Nat.pow_succ, Int.natCast_mul]
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        rw [h2c]; ac_rfl
      rw [h2m] at hq
      have hpos1 : (0 : Int) < ((2 ^ (m - 1) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have h2q : (2 : Int) * (-q) = 1 := by
        have : ((2 ^ (m - 1) : Nat) : Int) * (2 * (-q)) = ((2 ^ (m - 1) : Nat) : Int) * 1 := by
          calc ((2 ^ (m - 1) : Nat) : Int) * (2 * (-q))
              = -(2 * ((2 ^ (m - 1) : Nat) : Int) * q) := by rw [Int.mul_neg, Int.mul_neg]; ac_rfl
            _ = -(-((2 ^ (m - 1) : Nat) : Int)) := by rw [← hq]
            _ = ((2 ^ (m - 1) : Nat) : Int) * 1 := by omega
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    exact ⟨αs, hpres_αs, hnot_dy, hnot_lat, hlog_nontriv⟩

/-! ## Family 2: Infinite `d_Z = 3` Exact-Sharpness Family `qrmCode m` (`[[2^m - 1, 1, 3]]`, `∀ m ≥ 3`) -/

/-- `[[2^m - 1, 1, 3]]` Punctured Quantum Reed–Muller CSS code (`Simplex(m) ⊆ Simplex(m) ⊕ ⟨1⟩`, `k_2 = m`, `k_1 = m + 1`). -/
def qrmCode (m : Nat) : CSSCode (2 ^ m - 1) (m + 1) m where
  C1 := {
    basis := fun r i =>
      if h : r.val < m then natBit (i.val + 1) r.val else true
  }
  C2 := {
    basis := fun r i => natBit (i.val + 1) r.val
  }
  sub := by
    rintro _ ⟨a, rfl⟩
    refine ⟨fun r => if h : r.val < m then a ⟨r.val, h⟩ else false, ?_⟩
    funext i; unfold BinCode.encode; dsimp only [xorFin]
    simp only [Nat.lt_irrefl, ↓reduceDIte, Bool.false_and, Bool.xor_false]
    apply xorFin_congr; intro r
    have hr : r.castSucc.val < m := r.isLt
    simp only [hr, ↓reduceDIte]; rfl

theorem qrmCode_C2_dualDistGe3 (m : Nat) : (qrmCode m).C2.DualDistGe 3 := by
  intro z hznz hzwt
  have hex1 : ∃ i : Fin (2 ^ m - 1), z i = true := by
    by_cases h : ∃ i, z i = true
    · exact h
    · exfalso; apply hznz; funext i; cases hi : z i with | false => rfl | true => exact absurd ⟨i, hi⟩ h
  rcases hex1 with ⟨i, hi⟩
  by_cases hex2 : ∃ j : Fin (2 ^ m - 1), j ≠ i ∧ z j = true
  · rcases hex2 with ⟨j, hji, hj⟩
    have hzeq : z = xorVec (unitVec i) (unitVec j) := funext fun k => by
      unfold xorVec unitVec
      by_cases hki : k = i
      · subst hki; rw [hi, beq_self_eq_true, beq_false_of_ne (fun h => hji h.symm)]; rfl
      · by_cases hkj : k = j
        · subst hkj; rw [hj, beq_self_eq_true, beq_false_of_ne hji]; rfl
        · rw [beq_false_of_ne hki, beq_false_of_ne hkj]
          cases hk : z k with
          | false => rfl
          | true => exfalso; have := wt_ge_three (fun h => hji h.symm) (fun h => hki h.symm) (fun h => hkj h.symm) hi hj hk; omega
    -- Since `i.val + 1 ≠ j.val + 1` and both `< 2^m`, they differ at some bit `t : Fin m`!
    have hex_t : ∃ t : Fin m, natBit (i.val + 1) t.val ≠ natBit (j.val + 1) t.val := by
      by_cases h : ∃ t : Fin m, natBit (i.val + 1) t.val ≠ natBit (j.val + 1) t.val
      · exact h
      · exfalso
        have hvec : natToVec m (i.val + 1) = natToVec m (j.val + 1) := funext fun t => by
          by_cases he : natBit (i.val + 1) t.val = natBit (j.val + 1) t.val
          · exact he
          · exact absurd ⟨t, he⟩ h
        have hi_lt : i.val + 1 < 2 ^ m := by have := i.isLt; have := Nat.pow_pos (a := 2) (n := m) (by omega); omega
        have hj_lt : j.val + 1 < 2 ^ m := by have := j.isLt; have := Nat.pow_pos (a := 2) (n := m) (by omega); omega
        have h1 := vecToNat_natToVec m (i.val + 1) hi_lt
        have h2 := vecToNat_natToVec m (j.val + 1) hj_lt
        rw [hvec] at h1
        exact hji (Fin.ext (by omega))
    rcases hex_t with ⟨t, ht⟩
    refine ⟨(qrmCode m).C2.basis t, (qrmCode m).C2.basis_inCode t, ?_⟩
    rw [hzeq, dotMod2_xor_left, dotMod2_unit_left, dotMod2_unit_left]
    dsimp only [qrmCode]
    cases h1 : natBit (i.val + 1) t.val <;> cases h2 : natBit (j.val + 1) t.val <;> simp [h1, h2] at ht ⊢
  · -- `z = unitVec i`: since `i.val + 1 > 0` and `< 2^m`, some bit `t : Fin m` of `i.val + 1` is `true`!
    have hzeq : z = unitVec i := funext fun k => by
      unfold unitVec
      by_cases hki : k = i
      · subst hki; rw [hi, beq_self_eq_true]
      · rw [beq_false_of_ne hki]; cases hk : z k with | false => rfl | true => exact absurd ⟨k, hki, hk⟩ hex2
    have hex_t : ∃ t : Fin m, natBit (i.val + 1) t.val = true := by
      by_cases h : ∃ t : Fin m, natBit (i.val + 1) t.val = true
      · exact h
      · exfalso
        have hvec : natToVec m (i.val + 1) = natToVec m 0 := funext fun t => by
          dsimp only [natToVec]
          have h0 : natBit 0 t.val = false := by unfold natBit; rw [Nat.zero_div]; rfl
          rw [h0]
          cases ht : natBit (i.val + 1) t.val with | false => rfl | true => exact absurd ⟨t, ht⟩ h
        have hi_lt : i.val + 1 < 2 ^ m := by have := i.isLt; have := Nat.pow_pos (a := 2) (n := m) (by omega); omega
        have h1 := vecToNat_natToVec m (i.val + 1) hi_lt
        have h2 := vecToNat_natToVec m 0 (Nat.pow_pos (by omega))
        rw [hvec] at h1; omega
    rcases hex_t with ⟨t, ht⟩
    refine ⟨(qrmCode m).C2.basis t, (qrmCode m).C2.basis_inCode t, ?_⟩
    rw [hzeq, dotMod2_unit_left]; exact ht

theorem qrmCode_dZ_ge_3 (m : Nat) : (qrmCode m).DZGe 3 := by
  intro z hznz hzC2 _
  by_cases hlt : wt z < 3
  · exfalso
    rcases qrmCode_C2_dualDistGe3 m z hznz hlt with ⟨x, hx_in, hx_dot⟩
    rw [hzC2 x hx_in] at hx_dot; exact Bool.false_ne_true hx_dot
  · omega

/-- **Theorem 5b (Exact `d_Z = 3` Physical & Logical Sharpness for EVERY `m ≥ 3`, `qrmCode_sharp_exact`):**
For EVERY `m ≥ 3`, the `[[2^m - 1, 1, 3]]` code `qrmCode m` (`k_2 = m`, `k_1 = m + 1`, `d_Z ≥ 3`) satisfies:
1. **Upper Bound (from our Theorem 2a/2b):** EVERY preserving `α : Fin (2^m - 1) → G` satisfies
   `IsDyadic P (m - 2) α` (`p ≤ k_2 - 2`, strictly improving Reddy–Kashyap's `k_1 - 2 = m - 1`);
2. **Exact Physical & Logical Sharpness Witness:** the uniform rotation `α_U(i) = 1 / 2^(m-1)`
   (`R_Z(π / 2^(m-2))^{⊗ (2^m - 1)}`: Steane `S^†` for `m=3`, `[[15,1,3]]` `T^†` for `m=4`, `[[31,1,3]]` `√T^†` for `m=5`, ...)
   **PRESERVES `qrmCode m`**, AND satisfies BOTH:
   - **`¬ IsDyadic qPhaseGrp (m - 3) α_U`** (exact physical sharpness, hence `¬ (2^(m-2) • e_j ∈ Λ)`), AND
   - **`¬ (qrmCode m).LogicalPhaseDyadic qPhaseGrp (m - 3) α_U`** (exact logical-phase sharpness on `u = 1 ∈ C_1`)! -/
theorem qrmCode_sharp_exact (m : Nat) (hm : 3 ≤ m) :
    (∀ {G : Type} (P : PhaseGrp G) (α : Fin (2 ^ m - 1) → G),
      (qrmCode m).Preserves P α → IsDyadic P (m - 2) α) ∧
    (∃ αU : Fin (2 ^ m - 1) → QVal,
      (qrmCode m).Preserves qPhaseGrp αU ∧
      ¬ IsDyadic qPhaseGrp (m - 3) αU ∧
      ¬ (qrmCode m).LogicalPhaseDyadic qPhaseGrp (m - 3) αU) := by
  have hpow_m_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
  have hpow_sub1_pos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by omega)
  constructor
  · intro G P α hpres
    have h := (qrmCode m).isDyadic_of_C2_dualDist P (qrmCode_C2_dualDistGe3 m) (Nat.le_refl 3) (Nat.zero_le _) (by omega) hpres
    have heq : (m + 1) - 3 = m - 2 := by omega
    rw [heq] at h; exact h
  · -- Prove exact weight divisibility of `Simplex(m)` and pairwise intersections via `sumBin`!
    let αU : Fin (2 ^ m - 1) → QVal := fun _ => qMk 1 (2 ^ (m - 2 + 1)) (Nat.pow_pos (by omega))
    -- Helper: for ANY `f : BinVec m → Bool`, `wt (fun i : Fin (2^m - 1) => f (natToVec m (i.val + 1)))`
    -- equals `sumBin m (fun a => bitInt (f a)) - bitInt (f (zeroVec m))`!
    have hwt_qrm : ∀ (f : BinVec m → Bool),
        (wt (fun i : Fin (2 ^ m - 1) => f (natToVec m (i.val + 1))) : Int) =
        sumBin m (fun a => bitInt (f a)) - bitInt (f (zeroVec m)) := fun f => by
      have hcast_sum : ∀ (r : Nat) (g : Fin r → Bool),
          (wt g : Int) = sumFinInt r (fun i => bitInt (g i)) := by
        intro r g; unfold wt; induction r with
        | zero => rfl
        | succ r ihr =>
          dsimp only [sumFinNat, sumFinInt]; rw [Int.natCast_add, ihr (fun i => g i.castSucc)]
          cases g ⟨r, Nat.lt_succ_self r⟩ <;> rfl
      rw [hcast_sum]
      let gFull : Fin (2 ^ m) → Int := fun i => bitInt (f (natToVec m i.val))
      have hfull := sumFinInt_pow2_eq_sumBin m gFull
      have hshift : sumFinInt (2 ^ m) gFull = gFull ⟨0, hpow_m_pos⟩ +
          sumFinInt (2 ^ m - 1) (fun i => gFull ⟨i.val + 1, by have := i.isLt; omega⟩) := by
        have hgen : ∀ (r : Nat) (h : Fin (r + 1) → Int),
            sumFinInt (r + 1) h = h ⟨0, Nat.zero_lt_succ r⟩ + sumFinInt r (fun i => h ⟨i.val + 1, by have := i.isLt; omega⟩) := by
          intro r; induction r with
          | zero => intro h; dsimp only [sumFinInt]; omega
          | succ r ihr =>
            intro h
            have h1 : sumFinInt (r + 1) (fun i => h i.castSucc) =
                      h ⟨0, Nat.zero_lt_succ (r + 1)⟩ +
                      sumFinInt r (fun i => h ⟨i.val + 1, by have := i.isLt; omega⟩) :=
              ihr (fun i => h i.castSucc)
            change sumFinInt (r + 1) (fun i => h i.castSucc) + h ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ =
                   h ⟨0, Nat.zero_lt_succ (r + 1)⟩ +
                   (sumFinInt r (fun i => h ⟨i.val + 1, by have := i.isLt; omega⟩) + h ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)
            rw [h1]; omega
        have heq_m : 2 ^ m = (2 ^ m - 1) + 1 := by omega
        have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (g1 : Fin n1 → Int) (g2 : Fin n2 → Int),
            (∀ t (h1 : t < n1) (h2 : t < n2), g1 ⟨t, h1⟩ = g2 ⟨t, h2⟩) →
            sumFinInt n1 g1 = sumFinInt n2 g2 := by
          intro n1 n2 he; subst he; intro g1 g2 hg; exact sumFinInt_congr fun i => hg i.val i.isLt i.isLt
        rw [hcast (2 ^ m) ((2 ^ m - 1) + 1) heq_m gFull (fun i => gFull ⟨i.val, by omega⟩) (fun _ _ _ => rfl), hgen]
      have hg0 : gFull ⟨0, hpow_m_pos⟩ = bitInt (f (zeroVec m)) := by
        dsimp only [gFull]; congr 2; funext t; dsimp only [natToVec, zeroVec, natBit]; rw [Nat.zero_div]; rfl
      have hbin_eq : sumBin m (fun a => gFull ⟨vecToNat m a, vecToNat_lt m a⟩) = sumBin m (fun a => bitInt (f a)) :=
        sumBin_congr fun a => by
          dsimp only [gFull]; congr 2; funext t; dsimp only [natToVec]; exact natBit_vecToNat m a t
      rw [hbin_eq] at hfull
      rw [hshift, hg0] at hfull
      dsimp only [gFull] at hfull
      omega
    -- Every linear functional `L : BinVec m → Bool` has `2 * ∑_a bitInt(L a) ∈ {0, 2^m}`, so `2^(m-1) ∣ ∑_a bitInt(L a)`!
    have hlin_wt : ∀ (c : BinVec m), 2 ^ (m - 1) ∣ wt ((qrmCode m).C2.encode c) := fun c => by
      let L : BinVec m → Bool := fun a => dotMod2 c a
      have henc : (qrmCode m).C2.encode c = fun i => L (natToVec m (i.val + 1)) := funext fun i => rfl
      rw [henc]
      have hL0 : L (zeroVec m) = false := by
        dsimp only [L, dotMod2, zeroVec]
        rw [xorFin_congr (g := fun _ => false) (fun r => Bool.and_false _), xorFin_false]
      have hwt := hwt_qrm L
      rw [hL0] at hwt
      have h2sum : 2 * sumBin m (fun a => bitInt (L a)) =
          ((2 ^ m : Nat) : Int) - sumBin m (fun a => signBool (L a)) := by
        rw [← sumBin_mul_left 2]
        rw [sumBin_congr (fun a => bitInt_eq_sign (L a)), sumBin_sub, sumBin_const]; omega
      have hL_lin : ∀ a b, L (xorVec a b) = xor (L a) (L b) := fun a b => dotMod2_xor_right c a b
      by_cases hall0 : ∀ a, L a = false
      · rw [sumBin_sign_linear_zero L hall0] at h2sum
        have h0 : (wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) : Int) = 0 := by
          change (wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) : Int) = sumBin m (fun a => bitInt (L a)) - 0 at hwt
          omega
        have h0n : wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) = 0 := Int.ofNat.inj h0
        rw [h0n]; exact ⟨0, by omega⟩
      · have hnz : ∃ s, L s = true := by
          by_cases h : ∃ s, L s = true
          · exact h
          · exfalso; apply hall0; intro a; cases ha : L a with | false => rfl | true => exact absurd ⟨a, ha⟩ h
        rw [sumBin_sign_linear_nonzero L hL_lin hnz] at h2sum
        have h2m : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv => lhs; rw [hm_eq, Nat.pow_succ, Int.natCast_mul]
          have h2c : ((2 : Nat) : Int) = 2 := rfl
          rw [h2c]; ac_rfl
        have hval : (wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) : Int) = ((2 ^ (m - 1) : Nat) : Int) := by
          change (wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) : Int) = sumBin m (fun a => bitInt (L a)) - 0 at hwt
          omega
        have hvaln : wt (fun i : Fin (2 ^ m - 1) => L (natToVec m (i.val + 1))) = 2 ^ (m - 1) := Int.ofNat.inj hval
        rw [hvaln]; exact ⟨1, by omega⟩
    -- Every `u ∈ C_1` and `x ∈ C_2` has `2^(m-2) ∣ wt(u ⋆ x)`!
    have hand_wt : ∀ (b : BinVec (m + 1)) (c : BinVec m),
        2 ^ (m - 2) ∣ wt (andVec ((qrmCode m).C1.encode b) ((qrmCode m).C2.encode c)) := fun b c => by
      let bPre : BinVec m := fun r => b r.castSucc
      let c0 : Bool := b ⟨m, Nat.lt_succ_self m⟩
      let L1 : BinVec m → Bool := fun a => xor (dotMod2 bPre a) c0
      let L2 : BinVec m → Bool := fun a => dotMod2 c a
      have henc : andVec ((qrmCode m).C1.encode b) ((qrmCode m).C2.encode c) =
          fun i => L1 (natToVec m (i.val + 1)) && L2 (natToVec m (i.val + 1)) := funext fun i => by
        unfold andVec BinCode.encode; dsimp only [xorFin, qrmCode, L1, L2, dotMod2, bPre, c0, natToVec]
        simp only [Nat.lt_irrefl, ↓reduceDIte, Bool.and_true]
        congr 1; congr 1; apply xorFin_congr; intro r
        have hr : r.castSucc.val < m := r.isLt
        simp only [hr, ↓reduceDIte]; rfl
      rw [henc]
      have hL2_0 : L2 (zeroVec m) = false := by
        dsimp only [L2, dotMod2, zeroVec]
        rw [xorFin_congr (g := fun _ => false) (fun r => Bool.and_false _), xorFin_false]
      have hwt := hwt_qrm (fun a => L1 a && L2 a)
      rw [hL2_0, Bool.and_false] at hwt
      -- `4 * bitInt(L1 a && L2 a) = 1 - sign(L1 a) - sign(L2 a) + sign(xor (L1 a) (L2 a))`!
      have h4sum : 4 * sumBin m (fun a => bitInt (L1 a && L2 a)) =
          ((2 ^ m : Nat) : Int) - sumBin m (fun a => signBool (L1 a)) -
          sumBin m (fun a => signBool (L2 a)) + sumBin m (fun a => signBool (xor (L1 a) (L2 a))) := by
        rw [← sumBin_mul_left 4]
        have hpt : ∀ a : BinVec m, 4 * bitInt (L1 a && L2 a) =
            1 - signBool (L1 a) - signBool (L2 a) + signBool (xor (L1 a) (L2 a)) := fun a => by
          cases L1 a <;> cases L2 a <;> rfl
        rw [sumBin_congr hpt, sumBin_add, sumBin_sub, sumBin_sub, sumBin_const]; omega
      -- Helper: for any affine functional `a ↦ xor (dotMod2 d a) e`, `∑_a sign(xor (dotMod2 d a) e) ∈ {0, 2^m, -2^m}` (all divisible by `2^m`)!
      have haff_div : ∀ (d : BinVec m) (e : Bool),
          ((2 ^ m : Nat) : Int) ∣ sumBin m (fun a => signBool (xor (dotMod2 d a) e)) := fun d e => by
        rw [sumBin_congr (fun a => by rw [signBool_xor, Int.mul_comm]), sumBin_mul_left]
        by_cases hall0 : ∀ a, dotMod2 d a = false
        · rw [sumBin_sign_linear_zero _ hall0]; exact ⟨signBool e, by ac_rfl⟩
        · have hnz : ∃ s, dotMod2 d s = true := by
            by_cases h : ∃ s, dotMod2 d s = true
            · exact h
            · exfalso; apply hall0; intro a; cases ha : dotMod2 d a with | false => rfl | true => exact absurd ⟨a, ha⟩ h
          rw [sumBin_sign_linear_nonzero _ (dotMod2_xor_right d) hnz, Int.mul_zero]
          exact ⟨0, by omega⟩
      have hd1 : ((2 ^ m : Nat) : Int) ∣ sumBin m (fun a => signBool (L1 a)) := haff_div bPre c0
      have hd2 : ((2 ^ m : Nat) : Int) ∣ sumBin m (fun a => signBool (L2 a)) := by
        have h := haff_div c false
        have heq : (fun a => signBool (xor (dotMod2 c a) false)) = (fun a => signBool (L2 a)) := funext fun a => by
          dsimp only [L2]; rw [Bool.xor_false]
        rw [heq] at h; exact h
      have hd3 : ((2 ^ m : Nat) : Int) ∣ sumBin m (fun a => signBool (xor (L1 a) (L2 a))) := by
        have h := haff_div (xorVec bPre c) c0
        have heq : (fun a => signBool (xor (dotMod2 (xorVec bPre c) a) c0)) = (fun a => signBool (xor (L1 a) (L2 a))) :=
          funext fun a => by
            dsimp only [L1, L2]; rw [dotMod2_xor_left]
            cases dotMod2 bPre a <;> cases dotMod2 c a <;> cases c0 <;> rfl
        rw [heq] at h; exact h
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd2 with ⟨q2, hq2⟩
      rcases hd3 with ⟨q3, hq3⟩
      rw [hq1, hq2, hq3] at h4sum
      have h4m : ((2 ^ m : Nat) : Int) = 4 * ((2 ^ (m - 2) : Nat) : Int) := by
        have hm_eq : m = (m - 2) + 2 := by omega
        conv => lhs; rw [hm_eq, Nat.pow_add, Int.natCast_mul]
        have h4 : ((2 ^ 2 : Nat) : Int) = 4 := rfl
        rw [h4]; ac_rfl
      have hdiv_int : ((2 ^ (m - 2) : Nat) : Int) ∣ (wt (fun i : Fin (2 ^ m - 1) => L1 (natToVec m (i.val + 1)) && L2 (natToVec m (i.val + 1))) : Int) := by
        refine ⟨1 - q1 - q2 + q3, ?_⟩
        change (wt (fun i : Fin (2 ^ m - 1) => L1 (natToVec m (i.val + 1)) && L2 (natToVec m (i.val + 1))) : Int) =
               sumBin m (fun a => bitInt (L1 a && L2 a)) - 0 at hwt
        have hrhs : ((2 ^ m : Nat) : Int) - ((2 ^ m : Nat) : Int) * q1 - ((2 ^ m : Nat) : Int) * q2 + ((2 ^ m : Nat) : Int) * q3 =
                    4 * (((2 ^ (m - 2) : Nat) : Int) * (1 - q1 - q2 + q3)) := by
          rw [h4m]; simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
          have t1 : 4 * ((2 ^ (m - 2) : Nat) : Int) * q1 = 4 * (((2 ^ (m - 2) : Nat) : Int) * q1) := by ac_rfl
          have t2 : 4 * ((2 ^ (m - 2) : Nat) : Int) * q2 = 4 * (((2 ^ (m - 2) : Nat) : Int) * q2) := by ac_rfl
          have t3 : 4 * ((2 ^ (m - 2) : Nat) : Int) * q3 = 4 * (((2 ^ (m - 2) : Nat) : Int) * q3) := by ac_rfl
          rw [t1, t2, t3]
        rw [hrhs] at h4sum; omega
      rcases hdiv_int with ⟨q, hq⟩
      have hq_nn : 0 ≤ q := Classical.byContradiction fun hlt => by
        have hp : (0 : Int) < ((2 ^ (m - 2) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
        have : ((2 ^ (m - 2) : Nat) : Int) * (-q) ≥ ((2 ^ (m - 2) : Nat) : Int) * 1 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_neg, Int.mul_one] at this; omega
      refine ⟨q.toNat, ?_⟩
      have h2 : (((2 ^ (m - 2) * q.toNat : Nat) : Int)) = (wt (fun i : Fin (2 ^ m - 1) => L1 (natToVec m (i.val + 1)) && L2 (natToVec m (i.val + 1))) : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg hq_nn]; exact hq.symm
      exact Int.ofNat.inj h2.symm
    -- Apply Theorem 3b (`exact_uniform_rotation_divisibility`) at `p = m - 2`!
    have hpres_U : (qrmCode m).Preserves qPhaseGrp αU := by
      refine ((qrmCode m).exact_uniform_rotation_divisibility (m - 2)).mpr ⟨?_, ?_⟩
      · rintro _ ⟨c, rfl⟩
        have heq : m - 2 + 1 = m - 1 := by omega
        rw [heq]; exact hlin_wt c
      · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
        exact hand_wt b c
    -- Physical non-dyadicity at `p = m - 3`: `2^(m-2) • (1 / 2^(m-1)) = 1/2 ∉ ℤ`!
    have hnot_phys : ¬ IsDyadic qPhaseGrp (m - 3) αU := fun hdy => by
      have h0 := hdy ⟨0, by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega⟩
      have hm1 : m - 2 + 1 = m - 1 := by omega
      have hm2 : m - 3 + 1 = m - 2 := by omega
      rw [hm2] at h0
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt ((2 ^ (m - 2) : Nat) : Int) (qMk 1 (2 ^ (m - 2 + 1)) (Nat.pow_pos (by omega)))) at h0
      rw [qPhaseGrp_smulInt_qMk, Int.mul_one, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩
      have h2m : ((2 ^ (m - 2 + 1) : Nat) : Int) = 2 * ((2 ^ (m - 2) : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]; have h2 : ((2 : Nat) : Int) = 2 := rfl; rw [h2]; ac_rfl
      rw [h2m] at hq
      have hpos : (0 : Int) < ((2 ^ (m - 2) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have h2q : (2 : Int) * q = 1 := by
        have : ((2 ^ (m - 2) : Nat) : Int) * (2 * q) = ((2 ^ (m - 2) : Nat) : Int) * 1 := by
          calc ((2 ^ (m - 2) : Nat) : Int) * (2 * q)
              = 2 * ((2 ^ (m - 2) : Nat) : Int) * q := by ac_rfl
            _ = ((2 ^ (m - 2) : Nat) : Int) := hq.symm
            _ = ((2 ^ (m - 2) : Nat) : Int) * 1 := (Int.mul_one _).symm
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    -- Logical-phase non-dyadicity at `p = m - 3` on `u = 1 ∈ C_1`: `αU · 1 = (2^m - 1) / 2^(m-1)`, so `2^(m-2) • (αU · 1) = (2^m - 1) / 2 ∉ ℤ`!
    have hnot_log : ¬ (qrmCode m).LogicalPhaseDyadic qPhaseGrp (m - 3) αU := fun hlog => by
      have h1_in : (qrmCode m).C1.InCode (oneVec (2 ^ m - 1)) := by
        refine ⟨unitVec ⟨m, Nat.lt_succ_self m⟩, ?_⟩
        rw [(qrmCode m).C1.encode_unit]
        funext i; dsimp only [qrmCode, oneVec]; simp only [Nat.lt_irrefl, ↓reduceDIte]
      have h0 := hlog (oneVec (2 ^ m - 1)) h1_in
      have hm2 : m - 3 + 1 = m - 2 := by omega
      rw [hm2] at h0
      have hdot1 : qPhaseGrp.dotBin αU (oneVec (2 ^ m - 1)) =
          qMk ((2 ^ m - 1 : Nat) : Int) (2 ^ (m - 2 + 1)) (Nat.pow_pos (by omega)) := by
        unfold PhaseGrp.dotBin PhaseGrp.dotInt
        have hgen : ∀ (r : Nat),
            qPhaseGrp.sum r (fun _ => qPhaseGrp.smulInt (bitInt true) (qMk 1 (2 ^ (m - 2 + 1)) (Nat.pow_pos (by omega)))) =
            qMk (r : Int) (2 ^ (m - 2 + 1)) (Nat.pow_pos (by omega)) := by
          intro r; induction r with
          | zero =>
            dsimp only [PhaseGrp.sum]
            apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only; simp
          | succ r ihr =>
            dsimp only [PhaseGrp.sum]; rw [ihr]
            change qAdd (qMk (r : Int) (2 ^ (m - 2 + 1)) _) (qPhaseGrp.smulInt 1 (qMk 1 (2 ^ (m - 2 + 1)) _)) = _
            rw [qPhaseGrp.smulInt_one]
            apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only
            rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
            have h1 : (r : Int) * ((2 ^ (m - 2 + 1) : Nat) : Int) * ((2 ^ (m - 2 + 1) : Nat) : Int) =
                      (r : Int) * (((2 ^ (m - 2 + 1) : Nat) : Int) * ((2 ^ (m - 2 + 1) : Nat) : Int)) := by ac_rfl
            rw [h1, Int.add_mul, Int.one_mul]
        exact hgen (2 ^ m - 1)
      rw [hdot1] at h0
      change qPhaseGrp.IsIntVal (qPhaseGrp.smulInt ((2 ^ (m - 2) : Nat) : Int) (qMk ((2 ^ m - 1 : Nat) : Int) (2 ^ (m - 2 + 1)) _)) at h0
      rw [qPhaseGrp_smulInt_qMk, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩
      have h2m : ((2 ^ (m - 2 + 1) : Nat) : Int) = 2 * ((2 ^ (m - 2) : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]; have h2 : ((2 : Nat) : Int) = 2 := rfl; rw [h2]; ac_rfl
      rw [h2m] at hq
      have hpos : (0 : Int) < ((2 ^ (m - 2) : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have h2q : (2 : Int) * q = ((2 ^ m - 1 : Nat) : Int) := by
        have : ((2 ^ (m - 2) : Nat) : Int) * (2 * q) = ((2 ^ (m - 2) : Nat) : Int) * ((2 ^ m - 1 : Nat) : Int) := by
          calc ((2 ^ (m - 2) : Nat) : Int) * (2 * q)
              = 2 * ((2 ^ (m - 2) : Nat) : Int) * q := by ac_rfl
            _ = ((2 ^ (m - 2) : Nat) : Int) * ((2 ^ m - 1 : Nat) : Int) := hq.symm
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      have heven : 2 ∣ (2 ^ m) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq, Nat.pow_succ]; exact ⟨2 ^ (m - 1), by omega⟩
      rcases heven with ⟨t, ht⟩
      have hodd : ((2 ^ m - 1 : Nat) : Int) = 2 * (t : Int) - 1 := by
        have : 2 ^ m - 1 = 2 * t - 1 := by omega
        have ht_pos : 1 ≤ 2 * t := by omega
        omega
      omega
    exact ⟨αU, hpres_U, hnot_phys, hnot_log⟩

/-! ## Family 3: Infinite All-`L ≥ 3` 2D Toric Code `[[2 L^2, 2, L]]` Pauli-Only No-Go Theorem! -/

/-- Vertex star `X`-stabilizer at `(r, c) ∈ ℤ_L × ℤ_L` on the `2 L^2`-edge 2D Toric code.
Horizontal edges: `0 .. L^2 - 1` (`r * L + c`); Vertical edges: `L^2 .. 2 L^2 - 1` (`L^2 + r * L + c`). -/
def toricStar (L r c : Nat) : BinVec (2 * (L * L)) := fun e =>
  let r' := r % L
  let c' := c % L
  let rPrev := (r' + L - 1) % L
  let cPrev := (c' + L - 1) % L
  (e.val == r' * L + c') ||
  (e.val == r' * L + cPrev) ||
  (e.val == L * L + r' * L + c') ||
  (e.val == L * L + rPrev * L + c')

/-- Any CSS code on `2 L^2` qubits whose `X`-stabilizer space `C_2` contains all `L^2` vertex stars
(including the standard `[[2 L^2, 2, L]]` 2D Toric code for EVERY `L ≥ 3`!) admits **Pauli `Z` ONLY** (`p = 0`)! -/
theorem toric_stars_pauli_only {G : Type} (P : PhaseGrp G) (L : Nat) (hL : 3 ≤ L)
    {k1 k2 : Nat} (Q : CSSCode (2 * (L * L)) k1 k2)
    (hstars : ∀ r c : Nat, Q.C2.InCode (toricStar L r c))
    {α : Fin (2 * (L * L)) → G} (hpres : Q.Preserves P α) :
    IsDyadic P 0 α := by
  have hLpos : 0 < L := by omega
  apply Q.pauli_only_of_overlap_one P _ hpres
  intro e
  by_cases hhor : e.val < L * L
  · -- Horizontal edge `e = H(r, c)`: isolate via `toricStar L r c ⋆ toricStar L r (c + 1) = unitVec e`!
    let r := e.val / L
    let c := e.val % L
    have hr : r < L := Nat.div_lt_of_lt_mul (by omega)
    have hc : c < L := Nat.mod_lt e.val hLpos
    have he_eq : e.val = r * L + c := by
      have := Nat.div_add_mod e.val L; rw [Nat.mul_comm] at this; dsimp only [r, c]; omega
    refine ⟨toricStar L r c, toricStar L r (c + 1), hstars r c, Q.sub _ (hstars r (c + 1)), ?_⟩
    funext i; unfold andVec unitVec toricStar
    have hrm : r % L = r := Nat.mod_eq_of_lt hr
    have hcm : c % L = c := Nat.mod_eq_of_lt hc
    have hprev_c1 : ((c + 1) % L + L - 1) % L = c := by
      by_cases hlt : c + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        have : c + 1 + L - 1 = c + L := by omega
        rw [this, Nat.add_mod_right, hcm]
      · have hce : c + 1 = L := by omega
        rw [hce, Nat.mod_self]
        have : 0 + L - 1 = c := by omega
        rw [this, hcm]
    have hc1_ne_c : (c + 1) % L ≠ c := by
      by_cases hlt : c + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hce : c + 1 = L := by omega
        rw [hce, Nat.mod_self]; omega
    have hc1_ne_prev : (c + 1) % L ≠ (c + L - 1) % L := by
      by_cases hlt : c + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        by_cases hc0 : c = 0
        · rw [hc0, Nat.mod_eq_of_lt (by omega)]; omega
        · have : c + L - 1 = (c - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hce : c + 1 = L := by omega
        rw [hce, Nat.mod_self]
        have : c + L - 1 = (c - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hprev_lt : (c + L - 1) % L < L := Nat.mod_lt _ hLpos
    have hc1_lt : (c + 1) % L < L := Nat.mod_lt _ hLpos
    have hrp_lt : (r + L - 1) % L < L := Nat.mod_lt _ hLpos
    dsimp only; rw [hrm, hcm, hprev_c1]
    by_cases hie : i = e
    · subst hie; rw [beq_self_eq_true, he_eq]; simp
    · rw [beq_false_of_ne hie]
      have hne_val : i.val ≠ r * L + c := fun h => hie (Fin.ext (by omega))
      -- Show at least one of the two star indicators is false!
      have hdiv_uniq : ∀ r1 c1 r2 c2 : Nat, c1 < L → c2 < L → r1 * L + c1 = r2 * L + c2 → r1 = r2 ∧ c1 = c2 := by
        intro r1 c1 r2 c2 hc1 hc2 heq
        have hmod : (r1 * L + c1) % L = (r2 * L + c2) % L := congrArg (· % L) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod
        have hmul : r1 * L = r2 * L := by omega
        exact ⟨Nat.eq_of_mul_eq_mul_right hLpos hmul, hmod⟩
      have hlt_LL : ∀ a b : Nat, a < L → b < L → a * L + b < L * L := fun a b ha hb => by
        have := Nat.mul_le_mul_right L (show a + 1 ≤ L by omega)
        rw [Nat.succ_mul] at this; omega
      have hB1 := hlt_LL r ((c + 1) % L) hr hc1_lt
      have hB2 := hlt_LL r ((c + L - 1) % L) hr hprev_lt
      have hB3 := hlt_LL r c hr hc
      cases hst : ((((i.val == r * L + (c + 1) % L) || (i.val == r * L + c) || (i.val == L * L + r * L + (c + 1) % L) || (i.val == L * L + (r + L - 1) % L * L + (c + 1) % L)) &&
                   ((i.val == r * L + c) || (i.val == r * L + (c + L - 1) % L) || (i.val == L * L + r * L + c) || (i.val == L * L + (r + L - 1) % L * L + c)))) with
      | false => rfl
      | true =>
        exfalso
        rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB
        rcases hA with ((eA | eA) | eA) | eA <;> rcases hB with ((eB | eB) | eB) | eB
        all_goals
          first
          | exact hne_val eA
          | exact hne_val eB
          | (have := hdiv_uniq r ((c + 1) % L) r ((c + L - 1) % L) hc1_lt hprev_lt (by omega); exact hc1_ne_prev this.2)
          | (have := hdiv_uniq r ((c + 1) % L) r c hc1_lt hc (by omega); exact hc1_ne_c this.2)
          | (have := hdiv_uniq ((r + L - 1) % L) ((c + 1) % L) r c hc1_lt hc (by omega); exact hc1_ne_c this.2)
          | (have := hdiv_uniq r ((c + 1) % L) ((r + L - 1) % L) c hc1_lt hc (by omega); exact hc1_ne_c this.2)
          | (have := hdiv_uniq ((r + L - 1) % L) ((c + 1) % L) ((r + L - 1) % L) c hc1_lt hc (by omega); exact hc1_ne_c this.2)
          | exact hc1_ne_c (by omega)
          | omega
  · -- Vertical edge `e = V(r, c)`: isolate via `toricStar L r c ⋆ toricStar L (r + 1) c = unitVec e`!
    let off := e.val - L * L
    have hoff_lt : off < L * L := by have := e.isLt; omega
    let r := off / L
    let c := off % L
    have hr : r < L := Nat.div_lt_of_lt_mul (by omega)
    have hc : c < L := Nat.mod_lt off hLpos
    have he_eq : e.val = L * L + r * L + c := by
      have := Nat.div_add_mod off L; rw [Nat.mul_comm] at this; dsimp only [off, r, c] at *; omega
    refine ⟨toricStar L r c, toricStar L (r + 1) c, hstars r c, Q.sub _ (hstars (r + 1) c), ?_⟩
    funext i; unfold andVec unitVec toricStar
    have hrm : r % L = r := Nat.mod_eq_of_lt hr
    have hcm : c % L = c := Nat.mod_eq_of_lt hc
    have hprev_r1 : ((r + 1) % L + L - 1) % L = r := by
      by_cases hlt : r + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        have : r + 1 + L - 1 = r + L := by omega
        rw [this, Nat.add_mod_right, hrm]
      · have hre : r + 1 = L := by omega
        rw [hre, Nat.mod_self]
        have : 0 + L - 1 = r := by omega
        rw [this, hrm]
    have hr1_ne_r : (r + 1) % L ≠ r := by
      by_cases hlt : r + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hre : r + 1 = L := by omega
        rw [hre, Nat.mod_self]; omega
    have hr1_ne_prev : (r + 1) % L ≠ (r + L - 1) % L := by
      by_cases hlt : r + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
        by_cases hr0 : r = 0
        · rw [hr0, Nat.mod_eq_of_lt (by omega)]; omega
        · have : r + L - 1 = (r - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have hre : r + 1 = L := by omega
        rw [hre, Nat.mod_self]
        have : r + L - 1 = (r - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hr1_lt : (r + 1) % L < L := Nat.mod_lt _ hLpos
    have hrp_lt : (r + L - 1) % L < L := Nat.mod_lt _ hLpos
    have hcp_lt : (c + L - 1) % L < L := Nat.mod_lt _ hLpos
    dsimp only; rw [hrm, hcm, hprev_r1]
    by_cases hie : i = e
    · subst hie; rw [beq_self_eq_true, he_eq]; simp
    · rw [beq_false_of_ne hie]
      have hne_val : i.val ≠ L * L + r * L + c := fun h => hie (Fin.ext (by omega))
      have hdiv_uniq : ∀ r1 c1 r2 c2 : Nat, c1 < L → c2 < L → r1 * L + c1 = r2 * L + c2 → r1 = r2 ∧ c1 = c2 := by
        intro r1 c1 r2 c2 hc1 hc2 heq
        have hmod : (r1 * L + c1) % L = (r2 * L + c2) % L := congrArg (· % L) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod
        have hmul : r1 * L = r2 * L := by omega
        exact ⟨Nat.eq_of_mul_eq_mul_right hLpos hmul, hmod⟩
      have hlt_LL : ∀ a b : Nat, a < L → b < L → a * L + b < L * L := fun a b ha hb => by
        have := Nat.mul_le_mul_right L (show a + 1 ≤ L by omega)
        rw [Nat.succ_mul] at this; omega
      have hB1 := hlt_LL r c hr hc
      have hB2 := hlt_LL r ((c + L - 1) % L) hr hcp_lt
      have hB3 := hlt_LL ((r + 1) % L) c hr1_lt hc
      have hB4 := hlt_LL ((r + 1) % L) ((c + L - 1) % L) hr1_lt hcp_lt
      cases hst : ((((i.val == (r + 1) % L * L + c) || (i.val == (r + 1) % L * L + (c + L - 1) % L) || (i.val == L * L + (r + 1) % L * L + c) || (i.val == L * L + r * L + c)) &&
                   ((i.val == r * L + c) || (i.val == r * L + (c + L - 1) % L) || (i.val == L * L + r * L + c) || (i.val == L * L + (r + L - 1) % L * L + c)))) with
      | false => rfl
      | true =>
        exfalso
        rcases Bool.and_eq_true _ _ |>.mp hst with ⟨hA, hB⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at hA hB
        rcases hA with ((eA | eA) | eA) | eA <;> rcases hB with ((eB | eB) | eB) | eB
        all_goals
          first
          | exact hne_val eA
          | exact hne_val eB
          | (have := hdiv_uniq ((r + 1) % L) c r c hc hc (by omega); exact hr1_ne_r this.1)
          | (have := hdiv_uniq ((r + 1) % L) c r ((c + L - 1) % L) hc hcp_lt (by omega); exact hr1_ne_r this.1)
          | (have := hdiv_uniq ((r + 1) % L) ((c + L - 1) % L) r c hcp_lt hc (by omega); exact hr1_ne_r this.1)
          | (have := hdiv_uniq ((r + 1) % L) ((c + L - 1) % L) r ((c + L - 1) % L) hcp_lt hcp_lt (by omega); exact hr1_ne_r this.1)
          | (have := hdiv_uniq ((r + 1) % L) c ((r + L - 1) % L) c hc hc (by omega); exact hr1_ne_prev this.1)
          | omega

end CSSDyadicGates
