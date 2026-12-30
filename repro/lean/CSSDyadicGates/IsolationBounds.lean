import CSSDyadicGates.PhaseLattice

/-!
# Local Isolation-Degree Bounds, Support-Dimension Dominance, qLDPC Bounds, and Pauli/Clifford No-Go Theorems (`IsolationBounds`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats).

Proves **Theorems 1 and 4**:
1. **`andFold_inLattice` (2-Adic Schur-Product Closure; extends Camps-Moreno et al. `arXiv:2601.21514v2` Thm III.2 to `ℤ^n`):**
   For EVERY `r : Nat`, EVERY `x ∈ C2`, and EVERY `u : Fin r → BinVec n` with `∀ t, u t ∈ C1`,
   `2 ^ r • (u_0 ⋆ ... ⋆ u_{r-1} ⋆ x) ∈ Λ(C1, C2)`.
2. **`dyadic_at_of_isolation` (Theorem 1a — Exact Local Isolation-Degree Bound):**
   If `u_0 ⋆ ... ⋆ u_{r-1} ⋆ x = unitVec j` (`r ≥ 1`), then `2 ^ r • e_j ∈ Λ(C1, C2)`, so EVERY
   preserving `α : Fin n → G` satisfies `2 ^ r • (α j) ∈ ℤ` (i.e., `θ_j ∈ (π / 2^{r-1}) ℤ`).
   If `r = 0` (`unitVec j ∈ C2`), then `α j ∈ ℤ` (`θ_j ∈ 2π ℤ`, trivial `I_2`).
3. **`exists_isolation_of_support_span` (Theorem 1b — Dominance Over Support Dimension & `k1 - 2`):**
   When `Q.C1.DualDistGe 3`:
   - If `x ∈ C2` with `x j = true` and `C1|_{supp x}` is spanned by `x|_{supp x}` plus `s` vectors of `C1`,
     then there exist `u_1..u_s ∈ C1` with `u_1 ⋆ ... ⋆ u_s ⋆ x = unitVec j` (`r_j ≤ s`),
     proving `r_j ≤ m_j - 1 ≤ min(k1 - 1, wt(x) - 1)` — **universally dominating** Reddy–Kashyap's
     `p = k1 - 2` and giving **blocklength-independent qLDPC bound `p ≤ w_X - 2`**!
   - See `dyadic_of_qldpc_check_weight` (`p ≤ w_X - 2`) for the mechanized qLDPC check-weight corollary
     (no weakly self-dual `p ≤ w_X - 3` refinement is mechanized in this module).
4. **Theorem 4 (`pauli_only_of_overlap_one`, `clifford_only_of_overlap_two`):**
   - **Universal Pauli-Only qLDPC No-Go (`p = 0`):** if every qubit `j` has `x ∈ C2, u ∈ C1`
     with `u ⋆ x = unitVec j`, then EVERY preserving `α` satisfies `IsDyadic P 0 α` (`θ ∈ π ℤ^n`,
     Pauli `Z` ONLY!).
   - **Universal Clifford-Only No-Go (`p ≤ 1`):** if `Q.C1.DualDistGe 3` and every qubit `j`
     has `x ∈ C2, u ∈ C1` with `(u ⋆ x) j = true` and `wt (u ⋆ x) ≤ 2`, then EVERY preserving `α`
     satisfies `IsDyadic P 1 α` (`θ ∈ (π / 2) ℤ^n`, Clifford `S/Z` ONLY — zero transversal `T`/`CCZ`!).
-/

namespace CSSDyadicGates

namespace CSSCode

/-- Iterated bitwise intersection `u_0 ⋆ u_1 ⋆ ... ⋆ u_{r-1} ⋆ x`. -/
def andFold {n : Nat} : (r : Nat) → (Fin r → BinVec n) → BinVec n → BinVec n
  | 0, _, x => x
  | r + 1, u, x => andVec (u ⟨r, Nat.lt_succ_self r⟩) (andFold r (fun t => u t.castSucc) x)

theorem andFold_eval {n : Nat} :
    ∀ (r : Nat) (u : Fin r → BinVec n) (x : BinVec n) (i : Fin n),
      andFold r u x i = true ↔ x i = true ∧ ∀ t : Fin r, u t i = true
  | 0, _, x, i => ⟨fun h => ⟨h, fun t => Fin.elim0 t⟩, fun h => h.1⟩
  | r + 1, u, x, i => by
    dsimp only [andFold, andVec]
    rw [Bool.and_eq_true, andFold_eval r (fun t => u t.castSucc) x i]
    constructor
    · rintro ⟨hr, hx, hpre⟩
      refine ⟨hx, fun t => ?_⟩
      by_cases ht : t.val < r
      · have hcast : (⟨t.val, ht⟩ : Fin r).castSucc = t := Fin.ext rfl
        rw [← hcast]; exact hpre ⟨t.val, ht⟩
      · have htr : t.val = r := by have := t.isLt; omega
        have hteq : t = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext htr
        rw [hteq]; exact hr
    · rintro ⟨hx, hall⟩
      exact ⟨hall ⟨r, Nat.lt_succ_self r⟩, hx, fun t => hall t.castSucc⟩

/-- **2-Adic Schur-Product Closure (`andFold_inLattice`; extends Camps-Moreno et al. `arXiv:2601.21514v2` Thm III.2):**
For EVERY `r : Nat`, EVERY `x ∈ C2`, and EVERY `u_0..u_{r-1} ∈ C1`:
`2 ^ r • (u_0 ⋆ ... ⋆ u_{r-1} ⋆ x) ∈ Λ(C1, C2)`! -/
theorem andFold_inLattice {n k1 k2 : Nat} (Q : CSSCode n k1 k2) :
    ∀ (r : Nat) (u : Fin r → BinVec n) (x : BinVec n),
      (∀ t, Q.C1.InCode (u t)) → Q.C2.InCode x →
      Q.InLattice (fun i => ((2 ^ r : Nat) : Int) * bitInt (andFold r u x i)) := by
  -- Stronger inductive statement: for ALL `r : Nat`, ALL `v ∈ C1`, ALL `u : Fin r → C1`, ALL `x ∈ C2`:
  -- `2^(r+1) • (v ⋆ u_0 ⋆ ... ⋆ u_{r-1} ⋆ x) ∈ Λ(C1, C2)`!
  -- Wait: prove by induction on `r` directly using the identity:
  -- `2(a ⋆ b) = a + b - (a ⊕ b)`!
  -- Wait: in `andFold (r + 1) u x = u_r ⋆ (u_{r-1} ⋆ ... ⋆ u_0 ⋆ x)`:
  -- `2 * (a ⋆ y) = (y) + (a ⋆ y) ...` NO! Look at:
  -- `(u_0 ⊕ u_1) ⋆ x = u_0 ⋆ x + u_1 ⋆ x - 2(u_0 ⋆ u_1 ⋆ x)`!
  -- So at step `r + 1` (`r ≥ 1`), apply IH to `u_{r-1}`, to `u_r`, and to `u_{r-1} ⊕ u_r`!!
  have hstep : ∀ (r : Nat) (u : Fin (r + 1) → BinVec n) (x : BinVec n),
      (∀ t, Q.C1.InCode (u t)) → Q.C2.InCode x →
      Q.InLattice (fun i => ((2 ^ (r + 1) : Nat) : Int) * bitInt (andFold (r + 1) u x i)) := by
    intro r
    induction r with
    | zero =>
      intro u x hu hx
      have h1 := Q.inLattice_gen_two_and (hu ⟨0, Nat.zero_lt_succ 0⟩) hx
      have heq : (fun i => 2 * bitInt (andVec (u ⟨0, Nat.zero_lt_succ 0⟩) x i)) =
                 (fun i => ((2 ^ 1 : Nat) : Int) * bitInt (andFold 1 u x i)) := by
        funext i; rfl
      rw [← heq]; exact h1
    | succ r ih =>
      intro u x hu hx
      -- Let `a := u ⟨r, _⟩`, `b := u ⟨r + 1, _⟩`, `pre := fun t : Fin r => u t.castSucc.castSucc`!
      -- Apply IH to `snoc pre a`, `snoc pre b`, and `snoc pre (xorVec a b)`!
      let a := u ⟨r, by omega⟩
      let b := u ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
      let uA : Fin (r + 1) → BinVec n := fun t => u t.castSucc
      let uB : Fin (r + 1) → BinVec n := fun t =>
        if h : t.val < r then u ⟨t.val, by omega⟩ else b
      let uAB : Fin (r + 1) → BinVec n := fun t =>
        if h : t.val < r then u ⟨t.val, by omega⟩ else xorVec a b
      have hA := ih uA x (fun t => hu t.castSucc) hx
      have hB := ih uB x (fun t => by
        dsimp only [uB]; by_cases ht : t.val < r
        · simp only [ht, ↓reduceDIte]; exact hu ⟨t.val, by omega⟩
        · simp only [ht, ↓reduceDIte]; exact hu ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) hx
      have hAB := ih uAB x (fun t => by
        dsimp only [uAB]; by_cases ht : t.val < r
        · simp only [ht, ↓reduceDIte]; exact hu ⟨t.val, by omega⟩
        · simp only [ht, ↓reduceDIte]; exact Q.C1.xor_inCode (hu ⟨r, by omega⟩) (hu ⟨r + 1, Nat.lt_succ_self (r + 1)⟩)) hx
      have hcomb := inLattice_sub (InLattice.add hA hB) hAB
      have heq : (fun i => ((2 ^ (r + 1) : Nat) : Int) * bitInt (andFold (r + 1) uA x i) +
                           ((2 ^ (r + 1) : Nat) : Int) * bitInt (andFold (r + 1) uB x i) -
                           ((2 ^ (r + 1) : Nat) : Int) * bitInt (andFold (r + 1) uAB x i)) =
                 (fun i => ((2 ^ (r + 2) : Nat) : Int) * bitInt (andFold (r + 2) u x i)) := by
        funext i
        let y := andFold r (fun t : Fin r => u t.castSucc.castSucc) x i
        have hfA : andFold (r + 1) uA x i = (a i && y) := rfl
        have hfB : andFold (r + 1) uB x i = (b i && y) := by
          dsimp only [andFold, andVec, uB, y]
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          congr 1
          have hpre : (fun t : Fin r => if h : t.castSucc.val < r then u ⟨t.castSucc.val, by omega⟩ else b) =
                      (fun t : Fin r => u t.castSucc.castSucc) := funext fun t => by
            have ht : t.castSucc.val < r := t.isLt; simp only [ht, ↓reduceDIte]; rfl
          rw [hpre]
        have hfAB : andFold (r + 1) uAB x i = (xor (a i) (b i) && y) := by
          dsimp only [andFold, andVec, uAB, xorVec, y]
          simp only [Nat.lt_irrefl, ↓reduceDIte]
          congr 1
          have hpre : (fun t : Fin r => if h : t.castSucc.val < r then u ⟨t.castSucc.val, by omega⟩ else xorVec a b) =
                      (fun t : Fin r => u t.castSucc.castSucc) := funext fun t => by
            have ht : t.castSucc.val < r := t.isLt; simp only [ht, ↓reduceDIte]; rfl
          rw [hpre]
        have hfAll : andFold (r + 2) u x i = (b i && (a i && y)) := rfl
        have hp : ((2 ^ (r + 2) : Nat) : Int) = 2 * ((2 ^ (r + 1) : Nat) : Int) := by
          rw [Nat.pow_succ, Int.natCast_mul]; omega
        rw [hfA, hfB, hfAB, hfAll, hp]
        cases a i <;> cases b i <;> cases y <;>
        simp only [Bool.and_false, Bool.and_true,
                   Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
                   bitInt, Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [heq] at hcomb; exact hcomb
  intro r u x hu hx
  cases r with
  | zero =>
    have h0 := Q.inLattice_gen_C2 hx
    have heq : (fun i => bitInt (x i)) = (fun i => ((2 ^ 0 : Nat) : Int) * bitInt (andFold 0 u x i)) := by
      funext i; dsimp only [andFold]; simp
    rw [← heq]; exact h0
  | succ r' => exact hstep r' u x hu hx

/-- **Theorem 1a (Exact Local Isolation-Degree Bound, `dyadic_at_of_isolation`):**
If `u_0 ⋆ ... ⋆ u_{r-1} ⋆ x = unitVec j` (`u_t ∈ C1`, `x ∈ C2`), then `2 ^ r • e_j ∈ Λ(C1, C2)`,
so for EVERY `PhaseGrp G` (including `ℝ`!) and EVERY preserving `α`, `2 ^ r • (α j) ∈ ℤ`! -/
theorem dyadic_at_of_isolation {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    {α : Fin n → G} (hpres : Q.Preserves P α) (j : Fin n) (r : Nat)
    (u : Fin r → BinVec n) (x : BinVec n)
    (hu : ∀ t, Q.C1.InCode (u t)) (hx : Q.C2.InCode x)
    (hiso : andFold r u x = unitVec j) :
    P.IsIntVal (P.smulNat (2 ^ r) (α j)) := by
  have hlat := Q.andFold_inLattice r u x hu hx
  have heq : (fun i => ((2 ^ r : Nat) : Int) * bitInt (andFold r u x i)) =
             (fun i => if i = j then ((2 ^ r : Nat) : Int) else 0) := by
    funext i; rw [hiso]; unfold unitVec
    by_cases h : i = j
    · subst h; simp [bitInt]
    · simp [beq_false_of_ne h, bitInt, h]
  rw [heq] at hlat
  exact Q.dyadic_at_of_pow2_unit P hpres j r hlat

/-! ## Universal Dominance Over Support Dimension, `wt(x) - 1`, and `k1 - 2` (Theorem 1b) -/

/-- Helper: given `Q.C1.DualDistGe 3`, any `x ∈ C2` with `x j = true`, and any `i ≠ j` with `x i = true`,
there exists `u ∈ C1` with `u j = true` AND `u i = false`! -/
theorem exists_sep_one_zero {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (hd3 : Q.C1.DualDistGe 3)
    {x : BinVec n} (hx : Q.C2.InCode x) {j i : Fin n} (hij : i ≠ j) (hxj : x j = true) (hxi : x i = true) :
    ∃ u : BinVec n, Q.C1.InCode u ∧ u j = true ∧ u i = false := by
  let z := xorVec (unitVec i) (unitVec j)
  have hz_nz : z ≠ zeroVec n := fun h => by
    have := congrFun h i; dsimp only [z, xorVec, unitVec, zeroVec] at this
    simp [beq_false_of_ne hij] at this
  have hz_wt : wt z < 3 := by
    have h1 := wt_xor_le (unitVec i) (unitVec j); rw [wt_unit, wt_unit] at h1; dsimp only [z]; omega
  rcases hd3 z hz_nz hz_wt with ⟨v, hv_in, hv_dot⟩
  dsimp only [z] at hv_dot
  rw [dotMod2_xor_left, dotMod2_unit_left, dotMod2_unit_left] at hv_dot
  cases hvj : v j with
  | true =>
    have hvi : v i = false := by cases h : v i <;> simp [h, hvj] at hv_dot ⊢
    exact ⟨v, hv_in, hvj, hvi⟩
  | false =>
    have hvi : v i = true := by cases h : v i <;> simp [h, hvj] at hv_dot ⊢
    refine ⟨xorVec v x, Q.C1.xor_inCode hv_in (Q.sub x hx), ?_, ?_⟩
    · unfold xorVec; rw [hvj, hxj]; rfl
    · unfold xorVec; rw [hvi, hxi]; rfl

/-- **Weight Bound on Local Isolation (`exists_isolation_le_wt_sub_one`):**
When `Q.C1.DualDistGe 3`, for ANY `x ∈ C2` with `x j = true`, there exist `r ≤ wt x - 1`
codewords `u : Fin r → C1` isolating `j` (`andFold r u x = unitVec j`)!
In particular, for ANY qLDPC code where every qubit participates in an `X`-check of weight `≤ w_X`,
`p ≤ w_X - 2` (**completely independent of blocklength `n` and logical dimension `k`!**). -/
theorem exists_isolation_le_wt_sub_one {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (hd3 : Q.C1.DualDistGe 3)
    {x : BinVec n} (hx : Q.C2.InCode x) {j : Fin n} (hxj : x j = true) :
    ∃ (r : Nat) (u : Fin r → BinVec n),
      r ≤ wt x - 1 ∧ (∀ t, Q.C1.InCode (u t)) ∧ andFold r u x = unitVec j := by
  -- Clean direct induction on `d` with exact step count `r ≤ d`!
  have hstep : ∀ (d : Nat) (r0 : Nat) (u0 : Fin r0 → BinVec n),
      (∀ t, Q.C1.InCode (u0 t)) →
      andFold r0 u0 x j = true →
      wt (andFold r0 u0 x) ≤ d + 1 →
      ∃ (r : Nat) (u : Fin r → BinVec n),
        r ≤ r0 + d ∧ (∀ t, Q.C1.InCode (u t)) ∧ andFold r u x = unitVec j := by
    intro d; induction d with
    | zero =>
      intro r0 u0 hu0 hj0 hwt0
      refine ⟨r0, u0, by omega, hu0, ?_⟩
      funext i; unfold unitVec
      by_cases hij : i = j
      · subst hij; rw [hj0, beq_self_eq_true]
      · rw [beq_false_of_ne hij]
        cases hi : andFold r0 u0 x i with
        | false => rfl
        | true =>
          exfalso
          have := wt_ge_two (f := andFold r0 u0 x) hij hi hj0; omega
    | succ d ihd =>
      intro r0 u0 hu0 hj0 hwt0
      by_cases hex_other : ∃ i : Fin n, i ≠ j ∧ andFold r0 u0 x i = true
      · rcases hex_other with ⟨i0, hi0j, hi0t⟩
        have hxi0 : x i0 = true := ((andFold_eval r0 u0 x i0).mp hi0t).1
        rcases Q.exists_sep_one_zero hd3 hx hi0j hxj hxi0 with ⟨v, hv_in, hvj, hvi0⟩
        let u1 : Fin (r0 + 1) → BinVec n := fun t =>
          if h : t.val < r0 then u0 ⟨t.val, h⟩ else v
        have hu1_in : ∀ t, Q.C1.InCode (u1 t) := fun t => by
          dsimp only [u1]; by_cases h : t.val < r0 <;> simp only [h, ↓reduceDIte]
          · exact hu0 ⟨t.val, h⟩
          · exact hv_in
        have hfold1 : andFold (r0 + 1) u1 x = andVec v (andFold r0 u0 x) := by
          dsimp only [andFold, u1]; simp only [Nat.lt_irrefl, ↓reduceDIte]
          have hpre : (fun t : Fin r0 => if h : t.castSucc.val < r0 then u0 ⟨t.castSucc.val, h⟩ else v) = u0 :=
            funext fun t => by have ht : t.castSucc.val < r0 := t.isLt; simp only [ht, ↓reduceDIte]; rfl
          rw [hpre]
        have hj1 : andFold (r0 + 1) u1 x j = true := by rw [hfold1]; unfold andVec; rw [hvj, hj0]; rfl
        have hwt_drop : wt (andFold (r0 + 1) u1 x) + 1 ≤ wt (andFold r0 u0 x) := by
          rw [hfold1]
          have hdrop : ∀ (m : Nat) (a b : BinVec m) (k : Fin m), b k = true → a k = false →
              wt (andVec a b) + 1 ≤ wt b := by
            intro m; induction m with
            | zero => intro _ _ k; exact Fin.elim0 k
            | succ m ihm =>
              intro a b k hbk hak; unfold wt andVec; dsimp only [sumFinNat, bitNat]
              by_cases hk : k = ⟨m, Nat.lt_succ_self m⟩
              · subst hk
                have hle : ∀ (s : Nat) (p q : BinVec s), sumFinNat s (fun t => bitNat (p t && q t)) ≤ sumFinNat s (fun t => bitNat (q t)) := by
                  intro s; induction s with
                  | zero => intro _ _; exact Nat.le_refl 0
                  | succ s ihs =>
                    intro p q; dsimp only [sumFinNat]
                    have hsub := ihs (fun t => p t.castSucc) (fun t => q t.castSucc)
                    cases p ⟨s, Nat.lt_succ_self s⟩ <;> cases q ⟨s, Nat.lt_succ_self s⟩ <;>
                    dsimp only [bitNat] at hsub ⊢ <;>
                    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> omega
                have h1 := hle m (fun t => a t.castSucc) (fun t => b t.castSucc)
                dsimp only [bitNat] at h1
                simp only [hbk, hak, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
              · have hlt : k.val < m := by have hne : k.val ≠ m := fun e => hk (Fin.ext e); have := k.isLt; omega
                have hbk' : b (⟨k.val, hlt⟩ : Fin m).castSucc = true := by have hc : (⟨k.val, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl; rw [hc]; exact hbk
                have hak' : a (⟨k.val, hlt⟩ : Fin m).castSucc = false := by have hc : (⟨k.val, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl; rw [hc]; exact hak
                have h1 := ihm (fun t => a t.castSucc) (fun t => b t.castSucc) ⟨k.val, hlt⟩ hbk' hak'
                unfold wt andVec at h1; dsimp only [bitNat] at h1
                cases a ⟨m, Nat.lt_succ_self m⟩ <;> cases b ⟨m, Nat.lt_succ_self m⟩ <;>
                simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> omega
          exact hdrop n v (andFold r0 u0 x) i0 hi0t hvi0
        rcases ihd (r0 + 1) u1 hu1_in hj1 (by omega) with ⟨r, u, hr, hu, hiso⟩
        exact ⟨r, u, by omega, hu, hiso⟩
      · -- Already isolated (`andFold r0 u0 x = unitVec j`)!
        refine ⟨r0, u0, by omega, hu0, ?_⟩
        funext i; unfold unitVec
        by_cases hij : i = j
        · subst hij; rw [hj0, beq_self_eq_true]
        · rw [beq_false_of_ne hij]
          cases hi : andFold r0 u0 x i with | false => rfl | true => exact absurd ⟨i, hij, hi⟩ hex_other
  have hwt_pos : 1 ≤ wt x := wt_pos_of_ne_zero (fun h => by have := congrFun h j; rw [hxj] at this; exact Bool.false_ne_true this.symm)
  rcases hstep (wt x - 1) 0 (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) hxj (by dsimp only [andFold]; omega) with ⟨r, u, hr, hu, hiso⟩
  exact ⟨r, u, by omega, hu, hiso⟩

/-- **Theorem 1b (Universal Dominance Over Support-Restriction Dimension `m - 1`, `exists_isolation_of_support_span`):**
If `Q.C1.DualDistGe 3`, `x ∈ C2` with `x j = true`, and `C1|_{supp x}` is spanned by `x|_{supp x}`
together with `s` codewords `v_0, ..., v_{s-1} ∈ C1` (i.e., `dim(C1|_{supp x}) ≤ s + 1`), then
there exist `s` codewords `u : Fin s → C1` with `andFold s u x = unitVec j` (`r_j ≤ s`)!
In particular, taking `s = k1 - 1` (or `s = dim(C1|_{supp x}) - 1`), `r_j ≤ dim(C1|_{supp x}) - 1 ≤ k1 - 1`,
**universally dominating Reddy–Kashyap's `p = k1 - 2`!** -/
theorem exists_isolation_of_support_span {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (hd3 : Q.C1.DualDistGe 3)
    {x : BinVec n} (hx : Q.C2.InCode x) {j : Fin n} (hxj : x j = true)
    (s : Nat) (v : Fin s → BinVec n) (hv : ∀ t, Q.C1.InCode (v t))
    (hspan : ∀ w : BinVec n, Q.C1.InCode w →
      ∃ (c0 : Bool) (c : BinVec s),
        ∀ i : Fin n, x i = true → w i = xor (c0 && x i) (xorFin s (fun t => c t && v t i))) :
    ∃ u : Fin s → BinVec n, (∀ t, Q.C1.InCode (u t)) ∧ andFold s u x = unitVec j := by
  let u : Fin s → BinVec n := fun t => if v t j then v t else xorVec (v t) x
  have hu_in : ∀ t, Q.C1.InCode (u t) := fun t => by
    dsimp only [u]; cases v t j with
    | true => exact hv t
    | false => exact Q.C1.xor_inCode (hv t) (Q.sub x hx)
  have hu_j : ∀ t, u t j = true := fun t => by
    dsimp only [u]; cases h : v t j with
    | true => exact h
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; unfold xorVec; rw [h, hxj]; rfl
  refine ⟨u, hu_in, ?_⟩
  funext i; unfold unitVec
  by_cases hij : i = j
  · rw [hij, beq_self_eq_true]; exact (andFold_eval s u x j).mpr ⟨hxj, hu_j⟩
  · rw [beq_false_of_ne hij]
    cases hi : andFold s u x i with
    | false => rfl
    | true =>
      exfalso
      rcases (andFold_eval s u x i).mp hi with ⟨hxi, hall_i⟩
      -- Every `v t` agrees at `i` and `j` (because `u t i = true = u t j` and `x i = true = x j`)!
      have hv_ag : ∀ t : Fin s, v t i = v t j := fun t => by
        have ht := hall_i t; dsimp only [u] at ht
        cases hvtj : v t j with
        | true => rw [hvtj] at ht; simp only [↓reduceIte] at ht; exact ht
        | false =>
          rw [hvtj] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht
          unfold xorVec at ht; rw [hxi] at ht
          cases hvti : v t i <;> simp [hvti] at ht ⊢
      -- Hence EVERY `w ∈ C1` agrees at `i` and `j`, contradicting `Q.C1.DualDistGe 3`!
      rcases Q.exists_sep_one_zero hd3 hx hij hxj hxi with ⟨w, hw_in, hwj, hwi⟩
      rcases hspan w hw_in with ⟨c0, c, hc⟩
      have hwi_eq := hc i hxi
      have hwj_eq := hc j hxj
      rw [hxi] at hwi_eq; rw [hxj] at hwj_eq
      have hxf : xorFin s (fun t => c t && v t i) = xorFin s (fun t => c t && v t j) :=
        xorFin_congr fun t => by rw [hv_ag t]
      rw [hxf, ← hwj_eq, hwj, hwi] at hwi_eq
      exact Bool.false_ne_true hwi_eq

/-- **Blocklength-Independent qLDPC Bound (`dyadic_of_qldpc_check_weight`):**
If `Q.C1.DualDistGe 3` and every qubit `j` lies in an `X`-stabilizer `x ∈ C2` of weight `≤ w_X`
(`2 ≤ w_X`), then EVERY preserving `α : Fin n → G` satisfies `IsDyadic P (w_X - 2) α`
(angles in `(π / 2^(w_X - 2)) ℤ`, **independent of `n` and `k`!**). -/
theorem dyadic_of_qldpc_check_weight {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat}
    (Q : CSSCode n k1 k2) (hd3 : Q.C1.DualDistGe 3) (wX : Nat) (hwX : 2 ≤ wX)
    (hcov : ∀ j : Fin n, ∃ x : BinVec n, Q.C2.InCode x ∧ x j = true ∧ wt x ≤ wX)
    {α : Fin n → G} (hpres : Q.Preserves P α) :
    IsDyadic P (wX - 2) α := by
  intro j
  rcases hcov j with ⟨x, hx_in, hxj, hxwt⟩
  rcases Q.exists_isolation_le_wt_sub_one hd3 hx_in hxj with ⟨r, u, hr_le, hu_in, hiso⟩
  have h1 := Q.dyadic_at_of_isolation P hpres j r u x hu_in hx_in hiso
  have hr_le2 : r ≤ wX - 2 + 1 := by omega
  have hpow : 2 ^ (wX - 2 + 1) = 2 ^ (wX - 2 + 1 - r) * 2 ^ r := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, P.smulNat_mul]
  rcases h1 with ⟨z, hz⟩
  rw [hz, P.smulNat_ofInt]
  exact ⟨_, rfl⟩

/-! ## Theorem 4: Universal Pauli-Only (`r_j = 1`) and Clifford-Only (`r_j ≤ 2`) qLDPC No-Go Theorems -/

/-- **Theorem 4a (Universal Pauli-Only No-Go, `pauli_only_of_overlap_one`):**
If every qubit `j : Fin n` is the unique intersection `u ⋆ x = unitVec j` of some `x ∈ C2` and
`u ∈ C1` (e.g., ALL 2D Toric codes `[[2L^2, 2, L]]` for `L ≥ 3`, IBM `[[72, 12, 6]]` and Gross
`[[144, 12, 12]]` Bivariate Bicycle qLDPC codes, and 4-cycle-free HGP codes!), then EVERY
preserving transversal `Z`-rotation `α` satisfies `IsDyadic P 0 α` (`2 • (α j) ∈ ℤ`, i.e.,
`θ_j ∈ π ℤ` — physical Pauli `Z` ONLY, ZERO non-Pauli single-block transversal diagonal gates!). -/
theorem pauli_only_of_overlap_one {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat}
    (Q : CSSCode n k1 k2)
    (hov1 : ∀ j : Fin n, ∃ x u : BinVec n, Q.C2.InCode x ∧ Q.C1.InCode u ∧ andVec u x = unitVec j)
    {α : Fin n → G} (hpres : Q.Preserves P α) :
    IsDyadic P 0 α := by
  intro j
  rcases hov1 j with ⟨x, u, hx, hu, hux⟩
  exact Q.dyadic_at_of_isolation P hpres j 1 (fun _ => u) x (fun _ => hu) hx hux

/-- **Theorem 4b (Universal Clifford-Only No-Go, `clifford_only_of_overlap_two`):**
If `Q.C1.DualDistGe 3` and every qubit `j : Fin n` lies in an intersection `u ⋆ x` (`x ∈ C2`, `u ∈ C1`)
of weight `≤ 2` (e.g., Steane `[[7,1,3]]`, Golay `[[23,1,7]]`, Hamming `[[15,7,3]]`, `[[16,6,4]]`
RM(2,4)/RM(1,4), and 2D Color Codes!), then EVERY preserving transversal `Z`-rotation `α` satisfies
`IsDyadic P 1 α` (`4 • (α j) ∈ ℤ`, i.e., `θ_j ∈ (π / 2) ℤ` — physical Clifford `S/Z` ONLY,
ZERO non-Clifford transversal diagonal gates!). -/
theorem clifford_only_of_overlap_two {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat}
    (Q : CSSCode n k1 k2) (hd3 : Q.C1.DualDistGe 3)
    (hov2 : ∀ j : Fin n, ∃ x u : BinVec n,
      Q.C2.InCode x ∧ Q.C1.InCode u ∧ andVec u x j = true ∧ wt (andVec u x) ≤ 2)
    {α : Fin n → G} (hpres : Q.Preserves P α) :
    IsDyadic P 1 α := by
  intro j
  rcases hov2 j with ⟨x, u, hx, hu, huxj, huxwt⟩
  by_cases hex_other : ∃ i : Fin n, i ≠ j ∧ andVec u x i = true
  · rcases hex_other with ⟨i0, hi0j, hi0t⟩
    have hxj : x j = true := (Bool.and_eq_true _ _ |>.mp huxj).2
    have hxi0 : x i0 = true := (Bool.and_eq_true _ _ |>.mp hi0t).2
    rcases Q.exists_sep_one_zero hd3 hx hi0j hxj hxi0 with ⟨v, hv_in, hvj, hvi0⟩
    let us : Fin 2 → BinVec n := fun t => if t.val = 0 then u else v
    have hus_in : ∀ t : Fin 2, Q.C1.InCode (us t) := fun t => by
      dsimp only [us]; by_cases h : t.val = 0 <;> simp only [h, ↓reduceIte]; exact hu; exact hv_in
    have hiso : andFold 2 us x = unitVec j := by
      funext i; unfold unitVec
      change (v i && (u i && x i)) = (i == j)
      by_cases hij : i = j
      · subst hij; rw [beq_self_eq_true, hvj]; exact huxj
      · rw [beq_false_of_ne hij]
        by_cases hii0 : i = i0
        · subst hii0; rw [hvi0]; rfl
        · cases huxi : (u i && x i) with
          | false => exact Bool.and_false _
          | true =>
            exfalso
            have := wt_ge_three (f := andVec u x) hii0 hij hi0j huxi hi0t huxj; omega
    exact Q.dyadic_at_of_isolation P hpres j 2 us x hus_in hx hiso
  · -- Already weight 1 (`andVec u x = unitVec j`), so `2 • α_j ∈ ℤ`, hence `4 • α_j ∈ ℤ`!
    have hiso1 : andVec u x = unitVec j := by
      funext i; unfold unitVec
      by_cases hij : i = j
      · subst hij; rw [beq_self_eq_true]; exact huxj
      · rw [beq_false_of_ne hij]
        cases hi : andVec u x i with | false => rfl | true => exact absurd ⟨i, hij, hi⟩ hex_other
    have h1 := Q.dyadic_at_of_isolation P hpres j 1 (fun _ => u) x (fun _ => hu) hx hiso1
    rcases h1 with ⟨z, hz⟩
    change P.IsIntVal (P.smulNat (2 * 2) (α j))
    rw [P.smulNat_mul, hz, P.smulNat_ofInt]; exact ⟨_, rfl⟩

end CSSCode

end CSSDyadicGates
