import CSSDyadicGates.IsolationBounds

/-!
# Distance-Shortening Collapse (`d_Z ≥ 3`), Exact 2-Adic Lattice Duality, and Uniform Divisibility (`DistanceShortening`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats).

Proves **Theorems 2 and 3** (plus a pure-`Init` formalization of Reddy–Kashyap `arXiv:2612.42545v1`'s
`d_Z ≥ 2` bound `p ≤ k_1 - 2` for direct comparison):
1. **Walsh-Subcode Lattice Theorem (`pow2_sub_one_unit_inLattice_of_subcode`):**
   If `B : BinCode n (m + 1)` is a subcode of `Q.C2` on which coordinate `j` is nonzero and
   separated from every `i ≠ j`, then **`2 ^ m • e_j ∈ Λ(C_1, C_2)`**!
2. **Theorem 2a (`dyadic_of_C2_dualDist` — Distance-Shortening Collapse for ANY `d(C_2^⊥) ≥ 3`):**
   If `Q.C2.DualDistGe d` (`3 ≤ d`), `d - 3 ≤ n - 1`, and `d - 2 ≤ k2`, then EVERY preserving
   `α : Fin n → G` satisfies `2 ^ (k2 - d + 2) • (α j) ∈ ℤ` for all `j` — i.e.,
   **`p ≤ k_2 - d(C_2^⊥) + 1`** (when `k2 - d + 1 ≥ 0`, and `p = 0` whenever `k2 = d - 2`)!
   This lowers Reddy–Kashyap's `k_1 - 2` from `10` to `5` on Golay `[[23,1,7]]`, from `9` to `2`
   on `[[16,6,4]]`, and completely eliminates the logical dimension `k = k_1 - k_2`!
3. **Theorem 2b (`dyadic_collapse_of_dZ_ge_3` — Universal `d_Z ≥ 3` Collapse Without ANY `d(C_1^⊥)` Assumption):**
   For **EVERY** CSS code `Q : CSSCode n k1 k2` with `Q.DZGe 3` and `2 ≤ k2`, and **EVERY**
   `PhaseGrp G` (injective `ℤ ↪ G`, including `ℝ`) and preserving `α : Fin n → G`, there exists
   `α' : Fin n → G` with `Q.SameLogicalAction P α α'` AND **`IsDyadic P (k2 - 2) α'`**
   (hence ALSO **`Q.LogicalPhaseDyadic P (k2 - 2) α`**, simultaneously sharpening BOTH
   Reddy–Kashyap Theorem 3 (`k_1 - 2`) and Remark 2 (`k_2 - 1`) to `k_2 - 2`)!
4. **Reddy–Kashyap Theorem 3 (`dyadic_of_dZ_ge_2_RK`):**
   For EVERY CSS code `Q : CSSCode n k1 k2` with `Q.DZGe 2` and `2 ≤ k1`, every preserving `α`
   admits `α'` with `SameLogicalAction P Q α α'` and `IsDyadic P (k1 - 2) α'`.
5. **Theorem 3a (`int_subgroup_duality` & `exact_dyadic_lattice_duality`; cf. Ehara–Haruna `2612.16341v1` Thm 1):**
   Completely self-contained pure-`Init` Pontryagin duality for arbitrary additive subgroups
   `L ⊆ ℤ^n` via `QVal`: for EVERY `Q`, EVERY `j`, and EVERY `m : Nat`,
   **`2 ^ m • e_j ∈ Λ(C_1, C_2) ↔ ∀ α : Fin n → QVal, Q.Preserves qPhaseGrp α → qPhaseGrp.IsIntVal (qPhaseGrp.smulNat (2 ^ m) (α j))`**!
6. **Theorem 3b (`exact_uniform_rotation_divisibility`; formalizes Camps-Moreno et al. `2601.21514v2` Cor III.5):**
   Uniform transversal `Z`-rotation `R_Z(π / 2^p)^{⊗ n}` (`α_i = 1 / 2^(p+1)`) preserves `Q`
   **if and only if** `2^(p+1) ∣ wt(x)` for all `x ∈ C2` AND `2^p ∣ wt(u ⋆ x)` for all `u ∈ C1, x ∈ C2`!
-/

namespace CSSDyadicGates

/-! ## Exact Division by Positive `Nat` in `QVal` (for Constructive `ℤ^n` Duality) -/

def qDivNat (x : QVal) (d : Nat) (hd : 0 < d) : QVal :=
  Quotient.lift
    (fun a : QRat => qMk a.num (a.den * d) (Nat.mul_pos a.den_pos hd))
    (fun a b hab => by
      apply Quotient.sound; change QRat.equiv _ _
      have h : QRat.equiv a b := hab
      unfold QRat.equiv at h ⊢; dsimp only
      rw [Int.natCast_mul, Int.natCast_mul]
      calc a.num * ((b.den : Int) * (d : Int))
          = (a.num * (b.den : Int)) * (d : Int) := by ac_rfl
        _ = (b.num * (a.den : Int)) * (d : Int) := by rw [h]
        _ = b.num * ((a.den : Int) * (d : Int)) := by ac_rfl)
    x

theorem qPhaseGrp_smulNat_qDivNat (x : QVal) (d : Nat) (hd : 0 < d) :
    qPhaseGrp.smulNat d (qDivNat x d hd) = x := by
  induction x using Quotient.ind with | _ a =>
  change qPhaseGrp.smulInt (Int.ofNat d) (qMk a.num (a.den * d) (Nat.mul_pos a.den_pos hd)) = Quotient.mk qRatSetoid a
  rw [qPhaseGrp_smulInt_qMk]
  apply Quotient.sound; change QRat.equiv _ _
  unfold QRat.equiv; dsimp only
  rw [Int.ofNat_eq_natCast, Int.natCast_mul]; ac_rfl

theorem qPhaseGrp_smulInt_mul (a b : Int) (y : QVal) :
    qPhaseGrp.smulInt (a * b) y = qPhaseGrp.smulInt a (qPhaseGrp.smulInt b y) := by
  have hnat : ∀ (m : Nat) (z : QVal), qPhaseGrp.smulInt ((m : Int) * b) z = qPhaseGrp.smulNat m (qPhaseGrp.smulInt b z) := by
    intro m z; induction m with
    | zero => simp [PhaseGrp.smulNat, PhaseGrp.smulInt]
    | succ m ih =>
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, qPhaseGrp.smulInt_add_left, ih]; rfl
  cases a with
  | ofNat m => exact hnat m y
  | negSucc m =>
    rw [Int.negSucc_eq, Int.neg_mul, qPhaseGrp.smulInt_neg_left]
    have hm : ((m : Int) + 1) = ((m + 1 : Nat) : Int) := by rw [Int.natCast_add, Int.natCast_one]
    rw [hm, hnat (m + 1) y, qPhaseGrp.smulInt_neg_left]; rfl

theorem qPhaseGrp_smulInt_qDivNat_mul (r : Int) (d : Nat) (hd : 0 < d) (x : QVal) :
    qPhaseGrp.smulInt (r * (d : Int)) (qDivNat x d hd) = qPhaseGrp.smulInt r x := by
  rw [qPhaseGrp_smulInt_mul]
  have hd_eq : qPhaseGrp.smulInt (d : Int) (qDivNat x d hd) = x := qPhaseGrp_smulNat_qDivNat x d hd
  rw [hd_eq]

/-! ## Walsh-Subcode Lattice Engine & Theorem 2a/2b (`d_Z ≥ 3` Distance-Shortening Collapse) -/

namespace CSSCode

/-- **Walsh-Subcode Lattice Theorem (`pow2_sub_one_unit_inLattice_of_subcode`):**
If `B : BinCode n (m + 1)` is a subcode of `Q.C2` on which coordinate `j` is nonzero and separated
from every `i ≠ j`, then **`2 ^ m • e_j ∈ Λ(C_1, C_2)`**! -/
theorem pow2_sub_one_unit_inLattice_of_subcode {n k1 k2 m : Nat} (Q : CSSCode n k1 k2)
    (B : BinCode n (m + 1)) (hsub : ∀ v, B.InCode v → Q.C2.InCode v) (j : Fin n)
    (hj_nz : ∃ a, B.encode a j = true)
    (hj_sep : ∀ i : Fin n, i ≠ j → ∃ a, B.encode a i ≠ B.encode a j) :
    Q.InLattice (fun i => if i = j then ((2 ^ m : Nat) : Int) else 0) := by
  have hlat_sum : Q.InLattice (fun i => sumBin (m + 1) (fun a => (-signBool (B.encode a j)) * bitInt (B.encode a i))) :=
    inLattice_sumBin (m + 1)
      (fun a i => (-signBool (B.encode a j)) * bitInt (B.encode a i))
      (fun a => Q.inLattice_smulInt (-signBool (B.encode a j)) (Q.inLattice_gen_C2 (hsub _ ⟨a, rfl⟩)))
  have heq : (fun i => sumBin (m + 1) (fun a => (-signBool (B.encode a j)) * bitInt (B.encode a i))) =
             (fun i => if i = j then ((2 ^ m : Nat) : Int) else 0) := by
    funext i
    have h2 := sumBin_sign_mul_bit B.encode B.encode_xor j hj_nz hj_sep i
    have hneg : sumBin (m + 1) (fun a => (-signBool (B.encode a j)) * bitInt (B.encode a i)) =
                - sumBin (m + 1) (fun a => signBool (B.encode a j) * bitInt (B.encode a i)) := by
      have hpt : ∀ a : BinVec (m + 1), (-signBool (B.encode a j)) * bitInt (B.encode a i) =
          (-1) * (signBool (B.encode a j) * bitInt (B.encode a i)) := fun a => by
        cases B.encode a j <;> cases B.encode a i <;> rfl
      rw [sumBin_congr hpt, sumBin_mul_left (-1)]; omega
    rw [hneg]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at h2 ⊢
      rw [Nat.pow_succ, Int.natCast_mul] at h2
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      rw [h2c] at h2; omega
    · simp only [hij, ↓reduceIte] at h2 ⊢; omega
  rw [heq] at hlat_sum; exact hlat_sum

/-- **Theorem 2a (Distance-Shortening Collapse for ANY `d(C_2^⊥) ≥ 3`, `dyadic_of_C2_dualDist`):**
If `Q.C2.DualDistGe d` (`3 ≤ d`), `d - 3 ≤ n - 1`, and `d - 2 ≤ k2` (note: `d ≤ k2 + 1` holds by
the classical Singleton bound on `C_2^⊥` whenever `C_2` has full rank `k2`), then for EVERY
`PhaseGrp G` (injective `ℤ ↪ G`, including `ℝ`), EVERY preserving `α : Fin n → G`, and EVERY qubit `j`:
`2 ^ (k2 - d + 2) • (α j) ∈ ℤ`!
In particular, whenever `k2 ≥ d - 1` (`p := k2 - d + 1`), **`IsDyadic P (k2 - d + 1) α`**,
and when `k2 = d - 2`, `α j ∈ ℤ` (hence `IsDyadic P 0 α`)! -/
theorem dyadic_of_C2_dualDist {G : Type} (P : PhaseGrp G) {n k1 k2 d : Nat} (Q : CSSCode n k1 k2)
    (hd : Q.C2.DualDistGe d) (hd3 : 3 ≤ d) (hn : d - 3 ≤ n - 1) (hk : d - 2 ≤ k2)
    {α : Fin n → G} (hpres : Q.Preserves P α) (j : Fin n) :
    P.IsIntVal (P.smulNat (2 ^ ((k2 + 2) - d)) (α j)) := by
  let s := d - 3
  let T : List (Fin n) := ((finList n).erase j).take s
  have hfl_nd : (finList n).Nodup := finList_nodup n
  have her_nd : ((finList n).erase j).Nodup := hfl_nd.erase j
  have hT_nd : T.Nodup := her_nd.sublist (List.take_sublist s _)
  have hT_ne : ∀ c ∈ T, c ≠ j := fun c hc he => by
    subst he
    have hmem : c ∈ (finList n).erase c := (List.take_sublist s _).subset hc
    exact (List.Nodup.not_mem_erase hfl_nd) hmem
  have her_len : ((finList n).erase j).length = n - 1 := by
    rw [List.length_erase_of_mem (mem_finList j), finList_length]
  have hT_len : T.length = s := by
    dsimp only [T]; rw [List.length_take, her_len]; dsimp only [s]; omega
  rcases Q.C2.exists_shortened_subcode hd hd3 j T hT_nd hT_ne (by dsimp only [s] at hT_len; omega) (by dsimp only [s] at hT_len; omega)
    with ⟨B, hB_sub, _, _, hj_nz, hj_sep⟩
  have hdim : k2 - T.length = ((k2 + 2) - d) + 1 := by dsimp only [s] at hT_len; omega
  let B' : BinCode n (((k2 + 2) - d) + 1) := { basis := fun r => B.basis ⟨r.val, by omega⟩ }
  have hB'_enc : ∀ (a : BinVec (((k2 + 2) - d) + 1)),
      B'.encode a = B.encode (fun r => a ⟨r.val, by omega⟩) := fun a => by
    funext i; unfold BinCode.encode
    have hgen : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Bool) (f2 : Fin m2 → Bool),
        (∀ (t : Nat) (h1 : t < m1) (h2 : t < m2), f1 ⟨t, h1⟩ = f2 ⟨t, h2⟩) →
        xorFin m1 f1 = xorFin m2 f2 := by
      intro m1 m2 heq; subst heq; intro f1 f2 hf; exact xorFin_congr fun r => hf r.val r.isLt r.isLt
    exact hgen _ _ hdim.symm _ _ (fun _ _ _ => rfl)
  have hB'_sub : ∀ v, B'.InCode v → Q.C2.InCode v := by
    rintro _ ⟨a, rfl⟩; rw [hB'_enc]; exact hB_sub _ ⟨_, rfl⟩
  have hj_nz' : ∃ a, B'.encode a j = true := by
    rcases hj_nz with ⟨a, ha⟩
    refine ⟨fun r => a ⟨r.val, by omega⟩, ?_⟩
    rw [hB'_enc]; exact ha
  have hj_sep' : ∀ i : Fin n, i ≠ j → ∃ a, B'.encode a i ≠ B'.encode a j := fun i hij => by
    rcases hj_sep i hij with ⟨a, ha⟩
    refine ⟨fun r => a ⟨r.val, by omega⟩, ?_⟩
    rw [hB'_enc]; exact ha
  have hlat := Q.pow2_sub_one_unit_inLattice_of_subcode B' hB'_sub j hj_nz' hj_sep'
  exact Q.dyadic_at_of_pow2_unit P hpres j ((k2 + 2) - d) hlat

/-- Corollary of Theorem 2a in `IsDyadic` form (`p = (k2 + 1) - d` whenever `d - 1 ≤ k2`). -/
theorem isDyadic_of_C2_dualDist {G : Type} (P : PhaseGrp G) {n k1 k2 d : Nat} (Q : CSSCode n k1 k2)
    (hd : Q.C2.DualDistGe d) (hd3 : 3 ≤ d) (hn : d - 3 ≤ n - 1) (hk : d - 1 ≤ k2)
    {α : Fin n → G} (hpres : Q.Preserves P α) :
    IsDyadic P ((k2 + 1) - d) α := by
  intro j
  have h := Q.dyadic_of_C2_dualDist P hd hd3 hn (by omega) hpres j
  have heq : (k2 + 1) - d + 1 = (k2 + 2) - d := by omega
  rw [heq]; exact h

/-- Key link: `C1.DualDistGe 3 ∧ Q.DZGe 3 → C2.DualDistGe 3`! -/
theorem C2_dualDistGe3_of_C1_dualDistGe3_and_DZGe3 {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    (hc1 : Q.C1.DualDistGe 3) (hdz3 : Q.DZGe 3) : Q.C2.DualDistGe 3 := by
  intro z hznz hzwt
  by_cases hex : ∃ x, Q.C2.InCode x ∧ dotMod2 z x = true
  · exact hex
  · exfalso
    have hzC2 : ∀ x, Q.C2.InCode x → dotMod2 z x = false := fun x hx => by
      cases h : dotMod2 z x with | false => rfl | true => exact absurd ⟨x, hx, h⟩ hex
    have hzC1 : ∃ u, Q.C1.InCode u ∧ dotMod2 z u = true := hc1 z hznz hzwt
    have hge3 := hdz3 z hznz hzC2 hzC1
    omega

/-- **Theorem 2b (Universal `d_Z ≥ 3` Collapse Without ANY `d(C_1^⊥)` Assumption, `dyadic_collapse_of_dZ_ge_3`):**
For **EVERY** CSS code `Q : CSSCode n k1 k2` with `Q.DZGe 3` and `2 ≤ k2`, **EVERY**
`PhaseGrp G` (including `ℝ`!), and **EVERY** preserving `α : Fin n → G`:
1. There exists `α' : Fin n → G` with `Q.SameLogicalAction P α α'` AND **`IsDyadic P (k2 - 2) α'`**;
2. Consequently, **`Q.LogicalPhaseDyadic P (k2 - 2) α`**!
This simultaneously tightens Reddy–Kashyap Theorem 3 (`k_1 - 2`) and Remark 2 (`k_2 - 1`)
to **`k_2 - 2`**, completely eliminating the logical dimension `k = k_1 - k_2`! -/
theorem dyadic_collapse_of_dZ_ge_3 {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    (hdz3 : Q.DZGe 3) (hk2 : 2 ≤ k2) {α : Fin n → G} (hpres : Q.Preserves P α) :
    (∃ α' : Fin n → G, Q.SameLogicalAction P α α' ∧ IsDyadic P (k2 - 2) α') ∧
    Q.LogicalPhaseDyadic P (k2 - 2) α := by
  rcases Q.exists_merged_reduction with ⟨m, Q_R, rep, _, hQR_c1, hQR_dz, hQR_lift⟩
  rcases hQR_lift P α hpres with ⟨α_R, α', hpres_R, hsame, hdyad_lift, _, _⟩
  have hQR_c2 : Q_R.C2.DualDistGe 3 :=
    Q_R.C2_dualDistGe3_of_C1_dualDistGe3_and_DZGe3 hQR_c1 (hQR_dz 3 hdz3)
  have hdyad_R : IsDyadic P (k2 - 2) α_R := by
    have h := Q_R.isDyadic_of_C2_dualDist P hQR_c2 (Nat.le_refl 3) (Nat.zero_le _) (by omega) hpres_R
    have heq : (k2 + 1) - 3 = k2 - 2 := by omega
    rw [heq] at h; exact h
  have hdyad' : IsDyadic P (k2 - 2) α' := hdyad_lift (k2 - 2) hdyad_R
  refine ⟨⟨α', hsame, hdyad'⟩, ?_⟩
  intro y hy
  rw [← hsame y hy]
  exact Q.logicalPhaseDyadic_of_isDyadic P hdyad' y hy

/-- **Pure-`Init` Formalization of Reddy–Kashyap Theorem 3 (`dyadic_of_dZ_ge_2_RK`):**
For EVERY CSS code `Q : CSSCode n k1 k2` with `Q.DZGe 2` and `2 ≤ k1`, EVERY
`PhaseGrp G`, and EVERY preserving `α : Fin n → G`, there exists `α' : Fin n → G` with
`Q.SameLogicalAction P α α'` and `IsDyadic P (k1 - 2) α'` (and hence `LogicalPhaseDyadic P (k1 - 2) α`)! -/
theorem dyadic_of_dZ_ge_2_RK {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    (hdz2 : Q.DZGe 2) (hk1 : 2 ≤ k1) {α : Fin n → G} (hpres : Q.Preserves P α) :
    (∃ α' : Fin n → G, Q.SameLogicalAction P α α' ∧ IsDyadic P (k1 - 2) α') ∧
    Q.LogicalPhaseDyadic P (k1 - 2) α := by
  rcases Q.exists_merged_reduction with ⟨m, Q_R, rep, _, hQR_c1, hQR_dz, hQR_lift⟩
  rcases hQR_lift P α hpres with ⟨α_R, α', hpres_R, hsame, hdyad_lift, _, _⟩
  have hQR_dz2 : Q_R.DZGe 2 := hQR_dz 2 hdz2
  have hdyad_R : IsDyadic P (k1 - 2) α_R := by
    intro idx
    -- Step 1: Some `x ∈ Q_R.C2` has `x idx = true` (else `unitVec idx ∈ C2_R^⊥ \ C1_R^⊥`, contradicting `d_Z ≥ 2`)!
    have hex_x : ∃ x, Q_R.C2.InCode x ∧ x idx = true := by
      by_cases h : ∃ x, Q_R.C2.InCode x ∧ x idx = true
      · exact h
      · exfalso
        have hz_nz : unitVec idx ≠ zeroVec m := fun he => by have := congrFun he idx; simp [unitVec, zeroVec] at this
        have hz_C2 : ∀ x, Q_R.C2.InCode x → dotMod2 (unitVec idx) x = false := fun x hx => by
          rw [dotMod2_unit_left]; cases hxi : x idx with | false => rfl | true => exact absurd ⟨x, hx, hxi⟩ h
        have hz_C1 : ∃ u, Q_R.C1.InCode u ∧ dotMod2 (unitVec idx) u = true :=
          hQR_c1 (unitVec idx) hz_nz (by rw [wt_unit]; omega)
        have hge2 := hQR_dz2 (unitVec idx) hz_nz hz_C2 hz_C1
        rw [wt_unit] at hge2; omega
    rcases hex_x with ⟨x, hx_in, hx_idx⟩
    -- Step 2: Since `x ∈ Q_R.C1` is nonzero (`x = Q_R.C1.encode a0` with some `a0 p = true`),
    -- `Q_R.C1` is spanned by `x` plus the `k1 - 1` basis rows `skipP`!
    rcases Q_R.sub x hx_in with ⟨a0, ha0⟩
    have hex_p : ∃ p : Fin k1, a0 p = true := by
      by_cases h : ∃ p : Fin k1, a0 p = true
      · exact h
      · exfalso
        have ha0z : a0 = zeroVec k1 := funext fun r => by cases hr : a0 r with | false => rfl | true => exact absurd ⟨r, hr⟩ h
        rw [ha0z, Q_R.C1.encode_zero] at ha0
        have := congrFun ha0 idx; rw [hx_idx] at this; exact Bool.false_ne_true this
    rcases hex_p with ⟨p, hp⟩
    let s := k1 - 1
    have hs1 : s + 1 = k1 := by omega
    let skipP : Fin s → Fin k1 := fun t =>
      if h : t.val < p.val then ⟨t.val, by have := t.isLt; omega⟩
      else ⟨t.val + 1, by have := t.isLt; omega⟩
    let v : Fin s → BinVec m := fun t => Q_R.C1.basis (skipP t)
    have hspan : ∀ w : BinVec m, Q_R.C1.InCode w →
        ∃ (c0 : Bool) (c : BinVec s),
          ∀ i : Fin m, x i = true → w i = xor (c0 && x i) (xorFin s (fun t => c t && v t i)) := by
      rintro _ ⟨b, rfl⟩
      let c0 := b p
      let c : BinVec s := fun t => xor (b (skipP t)) (c0 && a0 (skipP t))
      refine ⟨c0, c, fun i _ => ?_⟩
      -- Prove `Q_R.C1.encode b i = xor (c0 && Q_R.C1.encode a0 i) (xorFin s (fun t => c t && v t i))`!
      rw [← ha0]
      -- Use a clean splitting identity on `Fin k1` via `s + 1 = k1`!
      have hsplit_fin : ∀ (q : Nat) (p0 : Fin (q + 1)) (g : Fin (q + 1) → Bool),
          xorFin (q + 1) g = xor (g p0) (xorFin q (fun t =>
            g (if h : t.val < p0.val then (⟨t.val, by have := t.isLt; omega⟩ : Fin (q + 1))
               else ⟨t.val + 1, by have := t.isLt; omega⟩))) := by
        intro q; induction q with
        | zero =>
          intro p0 g
          have hp0 : p0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := p0.isLt; omega)
          subst hp0; dsimp only [xorFin]; cases g ⟨0, Nat.zero_lt_succ 0⟩ <;> rfl
        | succ q ihq =>
          intro p0 g
          let endIdx : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
          by_cases hl : p0 = endIdx
          · subst hl
            conv => lhs; unfold xorFin
            have h1 : xorFin (q + 1) (fun t : Fin (q + 1) =>
                g (if h : t.val < endIdx.val then ⟨t.val, by have := t.isLt; omega⟩ else ⟨t.val + 1, by have := t.isLt; omega⟩)) =
                xorFin (q + 1) (fun t => g t.castSucc) :=
              xorFin_congr fun t => by have ht : t.val < endIdx.val := t.isLt; simp only [ht, ↓reduceDIte]; rfl
            rw [h1]; cases xorFin (q + 1) (fun t => g t.castSucc) <;> cases g endIdx <;> rfl
          · have hp_lt : p0.val < q + 1 := by have hne : p0.val ≠ q + 1 := fun h => hl (Fin.ext h); have := p0.isLt; omega
            let p' : Fin (q + 1) := ⟨p0.val, hp_lt⟩
            have hp_cast : p'.castSucc = p0 := Fin.ext rfl
            conv => lhs; unfold xorFin
            rw [ihq p' (fun t => g t.castSucc), hp_cast]
            conv => rhs; arg 2; unfold xorFin
            have h1 : xorFin q (fun t : Fin q =>
                g ((if h : t.val < p'.val then (⟨t.val, by have := t.isLt; omega⟩ : Fin (q + 1)) else ⟨t.val + 1, by have := t.isLt; omega⟩).castSucc)) =
                xorFin q (fun t : Fin q =>
                g (if h : t.castSucc.val < p0.val then (⟨t.castSucc.val, by have := t.isLt; omega⟩ : Fin (q + 2)) else ⟨t.castSucc.val + 1, by have := t.isLt; omega⟩)) :=
              xorFin_congr fun t => by
                by_cases ht : t.val < p0.val
                · have ht' : t.castSucc.val < p0.val := ht; have htp : t.val < p'.val := ht
                  simp only [htp, ht', ↓reduceDIte]; rfl
                · have ht' : ¬ (t.castSucc.val < p0.val) := ht; have htp : ¬ (t.val < p'.val) := ht
                  simp only [htp, ht', ↓reduceDIte]; rfl
            have hnot : ¬ (q < p0.val) := by omega
            have h2 : g (if h : q < p0.val then (⟨q, by omega⟩ : Fin (q + 2)) else ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) = g ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
              simp only [hnot, ↓reduceDIte]
            dsimp only; rw [h1, h2]
            cases g p0 <;> cases g ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ <;> cases xorFin q _ <;> rfl
      have hcast_xor : ∀ (g : Fin k1 → Bool),
          xorFin k1 g = xor (g p) (xorFin s (fun t => g (skipP t))) := fun g => by
        let p' : Fin (s + 1) := ⟨p.val, by omega⟩
        let g' : Fin (s + 1) → Bool := fun r => g ⟨r.val, by omega⟩
        have hg_eq : xorFin k1 g = xorFin (s + 1) g' := by
          have hgen : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Bool) (f2 : Fin m2 → Bool),
              (∀ (t : Nat) (h1 : t < m1) (h2 : t < m2), f1 ⟨t, h1⟩ = f2 ⟨t, h2⟩) →
              xorFin m1 f1 = xorFin m2 f2 := by
            intro m1 m2 heq; subst heq; intro f1 f2 hf; exact xorFin_congr fun r => hf r.val r.isLt r.isLt
          exact hgen _ _ hs1.symm g g' (fun _ _ _ => rfl)
        rw [hg_eq, hsplit_fin s p' g']
        have h1 : g' p' = g p := rfl
        have h2 : xorFin s (fun t : Fin s => g' (if h : t.val < p'.val then ⟨t.val, by have := t.isLt; omega⟩ else ⟨t.val + 1, by have := t.isLt; omega⟩)) =
                  xorFin s (fun t => g (skipP t)) :=
          xorFin_congr fun t => by
            dsimp only [g', skipP, p']
            by_cases ht : t.val < p.val <;> simp only [ht, ↓reduceDIte]
        rw [h1, h2]
      unfold BinCode.encode
      rw [hcast_xor (fun r => b r && Q_R.C1.basis r i), hcast_xor (fun r => a0 r && Q_R.C1.basis r i)]
      have hfac : ∀ (q : Nat) (b0 : Bool) (f : Fin q → Bool),
          (b0 && xorFin q f) = xorFin q (fun t => b0 && f t) := by
        intro q b0 f; induction q with
        | zero => cases b0 <;> rfl
        | succ q ihq => dsimp only [xorFin]; rw [← ihq]; cases b0 <;> cases xorFin q (fun t => f t.castSucc) <;> cases f ⟨q, Nat.lt_succ_self q⟩ <;> rfl
      have hdist : (c0 && xor (a0 p && Q_R.C1.basis p i) (xorFin s (fun t => a0 (skipP t) && Q_R.C1.basis (skipP t) i))) =
          xor (c0 && (a0 p && Q_R.C1.basis p i)) (xorFin s (fun t => c0 && (a0 (skipP t) && Q_R.C1.basis (skipP t) i))) := by
        rw [← hfac]
        cases c0 <;> cases (a0 p && Q_R.C1.basis p i) <;> cases xorFin s (fun t => a0 (skipP t) && Q_R.C1.basis (skipP t) i) <;> rfl
      rw [hdist, hp, Bool.true_and]
      have hcomb : xor (xorFin s (fun t => c0 && (a0 (skipP t) && Q_R.C1.basis (skipP t) i)))
                       (xorFin s (fun t => c t && v t i)) =
                   xorFin s (fun t => b (skipP t) && Q_R.C1.basis (skipP t) i) := by
        rw [← xorFin_xor]
        apply xorFin_congr; intro t
        dsimp only [c, v]
        cases c0 <;> cases b (skipP t) <;> cases a0 (skipP t) <;> cases Q_R.C1.basis (skipP t) i <;> rfl
      have hassoc : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by
        intro x y z; cases x <;> cases y <;> cases z <;> rfl
      rw [hassoc, hcomb]
    rcases Q_R.exists_isolation_of_support_span hQR_c1 hx_in hx_idx s v (fun t => Q_R.C1.basis_inCode (skipP t)) hspan
      with ⟨u, hu_in, hiso⟩
    have h1 := Q_R.dyadic_at_of_isolation P hpres_R idx s u x hu_in hx_in hiso
    have hs_eq : k1 - 2 + 1 = s := by omega
    rw [hs_eq]; exact h1
  have hdyad' : IsDyadic P (k1 - 2) α' := hdyad_lift (k1 - 2) hdyad_R
  refine ⟨⟨α', hsame, hdyad'⟩, ?_⟩
  intro y hy
  rw [← hsame y hy]
  exact Q.logicalPhaseDyadic_of_isDyadic P hdyad' y hy

end CSSCode

/-! ## Theorem 3a: Exact Constructive `ℤ^n` Lattice Pontryagin Duality (`exact_dyadic_lattice_duality`) -/

/-- Well-ordering of `Nat` via classical contradiction + strong induction (pure `Init`, standard axioms only). -/
private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) : ∃ m, P m ∧ ∀ k < m, ¬ P k :=
  Classical.byContradiction fun hno => by
    have hall : ∀ n, ¬ P n := fun n => by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hpn
        exact hno ⟨n, hpn, fun k hkn => ih k hkn⟩
    rcases h with ⟨n, hn⟩
    exact hall n hn

/-- **General Integer-Subgroup Pontryagin Duality (`int_subgroup_duality`):**
For ANY additive subgroup `L : (Fin n → Int) → Prop` of `ℤ^n` and ANY vector `v : Fin n → Int`:
`L v ↔ ∀ α : Fin n → QVal, (∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α w)) → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α v)`! -/
theorem int_subgroup_duality :
    ∀ (n : Nat) (L : (Fin n → Int) → Prop),
      L (fun _ => 0) →
      (∀ u w, L u → L w → L (fun i => u i + w i)) →
      (∀ u, L u → L (fun i => -u i)) →
      ∀ (v : Fin n → Int),
        (∀ α : Fin n → QVal,
          (∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α w)) →
          qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α v)) →
        L v := by
  intro n
  induction n with
  | zero =>
    intro L h0 _ _ v _
    have hv : v = fun _ => 0 := funext fun i => Fin.elim0 i
    rw [hv]; exact h0
  | succ n ih =>
    intro L h0 hadd hneg v hdual
    have hsmul : ∀ (c : Int) (u : Fin (n + 1) → Int), L u → L (fun i => c * u i) := by
      intro c u hu
      have hnat : ∀ m : Nat, L (fun i => (m : Int) * u i) := by
        intro m; induction m with
        | zero =>
          have heq : (fun i => ((0 : Nat) : Int) * u i) = fun _ => 0 := funext fun _ => by simp
          rw [heq]; exact h0
        | succ m ihm =>
          have heq : (fun i => ((m + 1 : Nat) : Int) * u i) = fun i => (m : Int) * u i + u i :=
            funext fun i => by rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          rw [heq]; exact hadd _ _ ihm hu
      cases c with
      | ofNat m => exact hnat m
      | negSucc m =>
        have heq : (fun i => Int.negSucc m * u i) = fun i => -(((m + 1 : Nat) : Int) * u i) :=
          funext fun i => by rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]
        rw [heq]; exact hneg _ (hnat (m + 1))
    have hsub : ∀ u w, L u → L w → L (fun i => u i - w i) := fun u w hu hw => by
      have heq : (fun i => u i - w i) = fun i => u i + (-w i) := funext fun _ => by omega
      rw [heq]; exact hadd _ _ hu (hneg _ hw)
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let snocInt : (Fin n → Int) → Int → (Fin (n + 1) → Int) := fun u z i =>
      if h : i.val < n then u ⟨i.val, h⟩ else z
    let L' : (Fin n → Int) → Prop := fun u => L (snocInt u 0)
    have hL'_0 : L' (fun _ => 0) := by
      have heq : snocInt (fun _ => 0) 0 = fun _ => 0 := funext fun i => by
        dsimp only [snocInt]; split <;> rfl
      unfold L'; rw [heq]; exact h0
    have hL'_add : ∀ u w, L' u → L' w → L' (fun i => u i + w i) := fun u w hu hw => by
      have heq : snocInt (fun i => u i + w i) 0 = fun i => snocInt u 0 i + snocInt w 0 i := funext fun i => by
        dsimp only [snocInt]; by_cases h : i.val < n <;> simp only [h, ↓reduceDIte]; omega
      unfold L'; rw [heq]; exact hadd _ _ hu hw
    have hL'_neg : ∀ u, L' u → L' (fun i => -u i) := fun u hu => by
      have heq : snocInt (fun i => -u i) 0 = fun i => -snocInt u 0 i := funext fun i => by
        dsimp only [snocInt]; by_cases h : i.val < n <;> simp only [h, ↓reduceDIte]; omega
      unfold L'; rw [heq]; exact hneg _ hu
    by_cases hpos : ∃ d : Nat, 0 < d ∧ ∃ w, L w ∧ w last = (d : Int)
    · -- Case 2: Nonzero last coordinate exists; take minimal positive `d` witnessed by `w0 ∈ L`!
      rcases exists_min_nat (fun d => 0 < d ∧ ∃ w, L w ∧ w last = (d : Int)) hpos
        with ⟨d, ⟨hd_pos, w0, hw0_L, hw0_last⟩, hd_min⟩
      -- Every `w ∈ L` has `(d : Int) ∣ w last`!
      have hd_div_L : ∀ w, L w → (d : Int) ∣ w last := fun w hw => by
        let q := w last / (d : Int)
        let r := w last % (d : Int)
        have hd_int_pos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd_pos
        have hrem_nn : 0 ≤ r := Int.emod_nonneg (w last) (by omega)
        have hrem_lt : r < (d : Int) := Int.emod_lt_of_pos (w last) hd_int_pos
        have hdiv_eq : (d : Int) * q + r = w last := by dsimp only [q, r]; rw [Int.emod_def]; omega
        by_cases hr0 : r = 0
        · exact ⟨q, by omega⟩
        · exfalso
          let w1 : Fin (n + 1) → Int := fun i => w i - q * w0 i
          have hw1_L : L w1 := hsub _ _ hw (hsmul q w0 hw0_L)
          have hw1_last : w1 last = r := by dsimp only [w1]; rw [hw0_last]; rw [Int.mul_comm] at hdiv_eq; omega
          have hr_pos : 0 < r := by omega
          have hr_nat_eq : (r.toNat : Int) = r := Int.toNat_of_nonneg hrem_nn
          exact hd_min r.toNat (by omega) ⟨by omega, w1, hw1_L, by rw [hr_nat_eq]; exact hw1_last⟩
      -- Step A: `(d : Int) ∣ v last` (test with `α = (0, ..., 0, 1 / d)`)!
      have hd_div_v : (d : Int) ∣ v last := by
        let α0 : Fin (n + 1) → QVal := fun i => if i = last then qMk 1 d hd_pos else qPhaseGrp.zero
        have hdot0 : ∀ u : Fin (n + 1) → Int, qPhaseGrp.dotInt α0 u = qMk (u last) d hd_pos := fun u => by
          unfold PhaseGrp.dotInt; dsimp only [PhaseGrp.sum]
          have hz : qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (u i.castSucc) (α0 i.castSucc)) = qPhaseGrp.zero := by
            rw [qPhaseGrp.sum_congr (g := fun _ => qPhaseGrp.zero) (fun i => by
              have hne : i.castSucc ≠ last := fun h => by have := congrArg Fin.val h; dsimp [last] at this; have := i.isLt; omega
              dsimp only [α0]; simp only [hne, ↓reduceIte]; exact qPhaseGrp.smulInt_zero_vec _), qPhaseGrp.sum_zero]
          rw [hz, qPhaseGrp.zero_add]
          have hlast0 : α0 last = qMk 1 d hd_pos := by dsimp only [α0]; simp only [↓reduceIte]
          change qPhaseGrp.smulInt (u last) (α0 last) = qMk (u last) d hd_pos
          rw [hlast0, qPhaseGrp_smulInt_qMk, Int.mul_one]
        have hα0_L : ∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α0 w) := fun w hw => by
          rw [hdot0 w, qMk_isIntVal_iff]; exact hd_div_L w hw
        have hα0_v := hdual α0 hα0_L
        rw [hdot0 v, qMk_isIntVal_iff] at hα0_v
        exact hα0_v
      rcases hd_div_v with ⟨qv, hqv⟩
      let v' : Fin (n + 1) → Int := fun i => v i - qv * w0 i
      have hv'_last : v' last = 0 := by dsimp only [v']; rw [hw0_last, hqv, Int.mul_comm]; omega
      let u : Fin n → Int := fun i => v' i.castSucc
      have hv'_snoc : v' = snocInt u 0 := funext fun i => by
        dsimp only [snocInt, u]
        by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]; rfl
        · have hin : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
          simp only [h, ↓reduceDIte]; rw [hin, hv'_last]
      -- Step B: Prove `L' u` by IH — lift any `β : Fin n → QVal` to `α := snoc β (- (1/d) * (β · w0_init))`!
      have hu_L' : L' u := by
        apply ih L' hL'_0 hL'_add hL'_neg u
        intro β hβ_L'
        let w0_init : Fin n → Int := fun i => w0 i.castSucc
        let cβ : QVal := qPhaseGrp.neg (qPhaseGrp.dotInt β w0_init)
        let α : Fin (n + 1) → QVal := fun i =>
          if h : i.val < n then β ⟨i.val, h⟩ else qDivNat cβ d hd_pos
        have hdot_split : ∀ z : Fin (n + 1) → Int,
            qPhaseGrp.dotInt α z =
            qPhaseGrp.add (qPhaseGrp.dotInt β (fun i => z i.castSucc))
                          (qPhaseGrp.smulInt (z last) (qDivNat cβ d hd_pos)) := fun z => by
          unfold PhaseGrp.dotInt; dsimp only [PhaseGrp.sum]
          have hpre : qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (z i.castSucc) (α i.castSucc)) =
                      qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (z i.castSucc) (β i)) :=
            qPhaseGrp.sum_congr fun i => by
              dsimp only [α]; have hi : i.castSucc.val < n := i.isLt; simp only [hi, ↓reduceDIte]; rfl
          have hlast : α last = qDivNat cβ d hd_pos := by
            dsimp only [α, last]; simp only [Nat.lt_irrefl, ↓reduceDIte]
          rw [hpre, hlast]
        have hdot_w0 : qPhaseGrp.dotInt α w0 = qPhaseGrp.zero := by
          rw [hdot_split w0, hw0_last]
          change qPhaseGrp.add (qPhaseGrp.dotInt β w0_init) (qPhaseGrp.smulNat d (qDivNat cβ d hd_pos)) = qPhaseGrp.zero
          rw [qPhaseGrp_smulNat_qDivNat]
          exact qPhaseGrp.add_neg (qPhaseGrp.dotInt β w0_init)
        have hα_L : ∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α w) := fun w hw => by
          rcases hd_div_L w hw with ⟨rw0, hrw0⟩
          let w_rem : Fin (n + 1) → Int := fun i => w i - rw0 * w0 i
          have hw_rem_L : L w_rem := hsub _ _ hw (hsmul rw0 w0 hw0_L)
          have hw_rem_last : w_rem last = 0 := by dsimp only [w_rem]; rw [hw0_last, hrw0, Int.mul_comm]; omega
          have hw_rem_L' : L' (fun i => w_rem i.castSucc) := by
            have heq : snocInt (fun i => w_rem i.castSucc) 0 = w_rem := funext fun i => by
              dsimp only [snocInt]
              by_cases h : i.val < n
              · simp only [h, ↓reduceDIte]; rfl
              · have hin : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
                simp only [h, ↓reduceDIte]; rw [hin, hw_rem_last]
            unfold L'; rw [heq]; exact hw_rem_L
          have hdot_rem : qPhaseGrp.dotInt α w = qPhaseGrp.dotInt β (fun i => w_rem i.castSucc) := by
            have h1 : qPhaseGrp.dotInt α w = qPhaseGrp.add (qPhaseGrp.dotInt α w_rem) (qPhaseGrp.smulInt rw0 (qPhaseGrp.dotInt α w0)) := by
              have hweq : w = fun i => w_rem i + rw0 * w0 i := funext fun i => by dsimp only [w_rem]; omega
              conv => lhs; rw [hweq]
              rw [qPhaseGrp.dotInt_add]
              congr 1
              unfold PhaseGrp.dotInt; rw [← qPhaseGrp.sum_smulInt]
              apply qPhaseGrp.sum_congr; intro i
              exact qPhaseGrp_smulInt_mul rw0 (w0 i) (α i)
            rw [h1, hdot_w0, qPhaseGrp.smulInt_zero_vec, qPhaseGrp.add_zero, hdot_split w_rem, hw_rem_last,
                qPhaseGrp.smulInt_zero, qPhaseGrp.add_zero]
          rw [hdot_rem]; exact hβ_L' _ hw_rem_L'
        have hα_v := hdual α hα_L
        have hdot_u : qPhaseGrp.dotInt β u = qPhaseGrp.dotInt α v := by
          have hv_eq : v = fun i => v' i + qv * w0 i := funext fun i => by dsimp only [v']; omega
          conv => rhs; rw [hv_eq]
          rw [qPhaseGrp.dotInt_add]
          have hqv_w0 : qPhaseGrp.dotInt α (fun i => qv * w0 i) = qPhaseGrp.zero := by
            have h1 : qPhaseGrp.dotInt α (fun i => qv * w0 i) = qPhaseGrp.smulInt qv (qPhaseGrp.dotInt α w0) := by
              unfold PhaseGrp.dotInt; rw [← qPhaseGrp.sum_smulInt]
              apply qPhaseGrp.sum_congr; intro i
              exact qPhaseGrp_smulInt_mul qv (w0 i) (α i)
            rw [h1, hdot_w0, qPhaseGrp.smulInt_zero_vec]
          rw [hqv_w0, qPhaseGrp.add_zero, hdot_split v', hv'_last, qPhaseGrp.smulInt_zero, qPhaseGrp.add_zero]
        rw [hdot_u]; exact hα_v
      -- Combine `v' ∈ L` and `w0 ∈ L` to conclude `v ∈ L`!
      have hv'_L : L v' := by rw [hv'_snoc]; exact hu_L'
      have hv_eq : v = fun i => v' i + qv * w0 i := funext fun i => by dsimp only [v']; omega
      rw [hv_eq]; exact hadd _ _ hv'_L (hsmul qv w0 hw0_L)
    · -- Case 1: Every `w ∈ L` has `w last = 0`!
      have hall0 : ∀ w, L w → w last = 0 := fun w hw =>
        Classical.byContradiction fun hne => by
          by_cases hgt : 0 < w last
          · have heq : ((w last).toNat : Int) = w last := Int.toNat_of_nonneg (by omega)
            exact hpos ⟨(w last).toNat, by omega, w, hw, heq.symm⟩
          · have hlt : 0 < -w last := by omega
            have heq : ((-w last).toNat : Int) = -w last := Int.toNat_of_nonneg (by omega)
            exact hpos ⟨(-w last).toNat, by omega, fun i => -w i, hneg w hw, heq.symm⟩
      -- Hence `v last = 0` too (else test `α = (0, ..., 0, 1 / (2 * |v last|))`)!
      have hv_last : v last = 0 :=
        Classical.byContradiction fun hne => by
          let D : Nat := 2 * (v last).natAbs
          have hD_pos : 0 < D := by
            have : 0 < (v last).natAbs := Int.natAbs_pos.mpr hne
            omega
          let α0 : Fin (n + 1) → QVal := fun i => if i = last then qMk 1 D hD_pos else qPhaseGrp.zero
          have hdot0 : ∀ z : Fin (n + 1) → Int, qPhaseGrp.dotInt α0 z = qMk (z last) D hD_pos := fun z => by
            unfold PhaseGrp.dotInt; dsimp only [PhaseGrp.sum]
            have hz : qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (z i.castSucc) (α0 i.castSucc)) = qPhaseGrp.zero := by
              rw [qPhaseGrp.sum_congr (g := fun _ => qPhaseGrp.zero) (fun i => by
                have hne' : i.castSucc ≠ last := fun h => by have := congrArg Fin.val h; dsimp [last] at this; have := i.isLt; omega
                dsimp only [α0]; simp only [hne', ↓reduceIte]; exact qPhaseGrp.smulInt_zero_vec _), qPhaseGrp.sum_zero]
            rw [hz, qPhaseGrp.zero_add]
            have hlast0 : α0 last = qMk 1 D hD_pos := by dsimp only [α0]; simp only [↓reduceIte]
            change qPhaseGrp.smulInt (z last) (α0 last) = qMk (z last) D hD_pos
            rw [hlast0, qPhaseGrp_smulInt_qMk, Int.mul_one]
          have hα0_L : ∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α0 w) := fun w hw => by
            rw [hdot0 w, hall0 w hw, qMk_isIntVal_iff]; exact ⟨0, by omega⟩
          have hα0_v := hdual α0 hα0_L
          rw [hdot0 v, qMk_isIntVal_iff] at hα0_v
          rcases hα0_v with ⟨m, hm⟩
          have habs : (v last).natAbs = D * m.natAbs := by
            have h1 := congrArg Int.natAbs hm
            rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
          have hpos_v : 0 < (v last).natAbs := Int.natAbs_pos.mpr hne
          cases hm0 : m.natAbs with
          | zero => rw [hm0, Nat.mul_zero] at habs; omega
          | succ k =>
            rw [hm0] at habs
            have : D * (k + 1) ≥ 2 * (v last).natAbs := by
              dsimp only [D]; exact Nat.le_mul_of_pos_right (2 * (v last).natAbs) (Nat.succ_pos k)
            omega
      -- Project `v` onto `Fin n` and conclude by IH!
      let u : Fin n → Int := fun i => v i.castSucc
      have hv_snoc : v = snocInt u 0 := funext fun i => by
        dsimp only [snocInt, u]
        by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]; rfl
        · have hin : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
          simp only [h, ↓reduceDIte]; rw [hin, hv_last]
      have hu_L' : L' u := by
        apply ih L' hL'_0 hL'_add hL'_neg u
        intro β hβ_L'
        let α : Fin (n + 1) → QVal := fun i => if h : i.val < n then β ⟨i.val, h⟩ else qPhaseGrp.zero
        have hdot_eq : ∀ z : Fin (n + 1) → Int, qPhaseGrp.dotInt α z = qPhaseGrp.dotInt β (fun i => z i.castSucc) := fun z => by
          unfold PhaseGrp.dotInt; dsimp only [PhaseGrp.sum]
          have hpre : qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (z i.castSucc) (α i.castSucc)) =
                      qPhaseGrp.sum n (fun i : Fin n => qPhaseGrp.smulInt (z i.castSucc) (β i)) :=
            qPhaseGrp.sum_congr fun i => by
              dsimp only [α]; have hi : i.castSucc.val < n := i.isLt; simp only [hi, ↓reduceDIte]; rfl
          have hlast : α last = qPhaseGrp.zero := by
            dsimp only [α, last]; simp only [Nat.lt_irrefl, ↓reduceDIte]
          rw [hpre, hlast, qPhaseGrp.smulInt_zero_vec, qPhaseGrp.add_zero]
        have hα_L : ∀ w, L w → qPhaseGrp.IsIntVal (qPhaseGrp.dotInt α w) := fun w hw => by
          rw [hdot_eq w]
          have hw_L' : L' (fun i => w i.castSucc) := by
            have heq : snocInt (fun i => w i.castSucc) 0 = w := funext fun i => by
              dsimp only [snocInt]
              by_cases h : i.val < n
              · simp only [h, ↓reduceDIte]; rfl
              · have hin : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
                simp only [h, ↓reduceDIte]; rw [hin, hall0 w hw]
            unfold L'; rw [heq]; exact hw
          exact hβ_L' _ hw_L'
        have hα_v := hdual α hα_L
        rw [hdot_eq v] at hα_v; exact hα_v
      rw [hv_snoc]; exact hu_L'

namespace CSSCode

/-- **Theorem 3a (Exact 2-Adic Phase-Lattice Duality, `exact_dyadic_lattice_duality`; cf. Ehara–Haruna `2612.16341v1` Thm 1):**
For EVERY CSS code `Q : CSSCode n k1 k2`, EVERY qubit `j : Fin n`, and EVERY `m : Nat`:
`2 ^ m • e_j ∈ Λ(C_1, C_2)` **IF AND ONLY IF** EVERY rational preserving transversal `Z`-rotation
`α : Fin n → QVal` satisfies `2 ^ m • (α j) ∈ ℤ` (which in turn forces `2 ^ m • (α j) ∈ ℤ` over
**EVERY** `PhaseGrp G` with injective `ℤ ↪ G`, including `ℝ`)! -/
theorem exact_dyadic_lattice_duality {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (j : Fin n) (m : Nat) :
    Q.InLattice (fun i => if i = j then ((2 ^ m : Nat) : Int) else 0) ↔
    ∀ α : Fin n → QVal, Q.Preserves qPhaseGrp α →
      qPhaseGrp.IsIntVal (qPhaseGrp.smulNat (2 ^ m) (α j)) := by
  constructor
  · intro hlat α hpres
    exact Q.dyadic_at_of_pow2_unit qPhaseGrp hpres j m hlat
  · intro hall
    apply int_subgroup_duality n Q.InLattice InLattice.zero (fun _ _ => InLattice.add) (fun _ => InLattice.neg)
    intro α hα_lat
    have hpres : Q.Preserves qPhaseGrp α := fun u hu x hx => by
      have h := hα_lat _ (InLattice.gen_step hu hx)
      rw [qPhaseGrp.dotInt_sub] at h; exact h
    rw [qPhaseGrp.dotInt_unit]
    exact hall α hpres

/-- **Theorem 3b (Uniform-Rotation Divisibility, `exact_uniform_rotation_divisibility`; Camps-Moreno et al. `2601.21514v2` Cor III.5):**
The uniform transversal physical `Z`-rotation `R_Z(π / 2^p)^{⊗ n}` (corresponding to `α_i = 1 / 2^(p + 1)`)
preserves `Q = CSS(C_1, C_2)` **IF AND ONLY IF**:
1. `2 ^ (p + 1) ∣ wt(x)` for EVERY `x ∈ C_2`, AND
2. `2 ^ p ∣ wt(u ⋆ x)` for EVERY `u ∈ C_1` and `x ∈ C_2`! -/
theorem exact_uniform_rotation_divisibility {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (p : Nat) :
    Q.Preserves qPhaseGrp (fun _ => qMk 1 (2 ^ (p + 1)) (Nat.pow_pos (by omega))) ↔
    (∀ x, Q.C2.InCode x → 2 ^ (p + 1) ∣ wt x) ∧
    (∀ u, Q.C1.InCode u → ∀ x, Q.C2.InCode x → 2 ^ p ∣ wt (andVec u x)) := by
  have hpow_pos : 0 < 2 ^ (p + 1) := Nat.pow_pos (by omega)
  let α : Fin n → QVal := fun _ => qMk 1 (2 ^ (p + 1)) hpow_pos
  have hdot_wt : ∀ v : BinVec n, qPhaseGrp.dotBin α v = qMk (wt v : Int) (2 ^ (p + 1)) hpow_pos := fun v => by
    unfold PhaseGrp.dotBin PhaseGrp.dotInt wt
    have hgen : ∀ (r : Nat) (f : Fin r → Bool),
        qPhaseGrp.sum r (fun i => qPhaseGrp.smulInt (bitInt (f i)) (qMk 1 (2 ^ (p + 1)) hpow_pos)) =
        qMk ((sumFinNat r (fun i => bitNat (f i)) : Nat) : Int) (2 ^ (p + 1)) hpow_pos := by
      intro r; induction r with
      | zero =>
        intro _; dsimp only [PhaseGrp.sum, sumFinNat]
        apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only; simp
      | succ r ihr =>
        intro f; dsimp only [PhaseGrp.sum, sumFinNat]
        rw [ihr (fun i => f i.castSucc), qPhaseGrp_smulInt_qMk, Int.mul_one]
        apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only
        rw [Int.natCast_mul, Int.natCast_add, Int.add_mul]
        cases f ⟨r, Nat.lt_succ_self r⟩ with
        | false =>
          dsimp only [bitInt, bitNat]
          simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_mul, Int.add_zero]
          ac_rfl
        | true =>
          dsimp only [bitInt, bitNat]
          simp only [↓reduceIte, Int.natCast_one, Int.one_mul]
          rw [Int.add_mul, Int.one_mul]; ac_rfl
    exact hgen n v
  have hsub_wt : ∀ u x : BinVec n,
      qPhaseGrp.sub (qPhaseGrp.dotBin α (xorVec u x)) (qPhaseGrp.dotBin α u) =
      qMk ((wt x : Int) - 2 * (wt (andVec u x) : Int)) (2 ^ (p + 1)) hpow_pos := fun u x => by
    rw [hdot_wt, hdot_wt]
    have hwt_xor : (wt (xorVec u x) : Int) - (wt u : Int) = (wt x : Int) - 2 * (wt (andVec u x) : Int) := by
      unfold wt xorVec andVec
      have hgen : ∀ (r : Nat) (a b : BinVec r),
          (sumFinNat r (fun i => bitNat (xor (a i) (b i))) : Int) - (sumFinNat r (fun i => bitNat (a i)) : Int) =
          (sumFinNat r (fun i => bitNat (b i)) : Int) - 2 * (sumFinNat r (fun i => bitNat (a i && b i)) : Int) := by
        intro r; induction r with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro a b; dsimp only [sumFinNat]
          have h1 := ihr (fun i => a i.castSucc) (fun i => b i.castSucc)
          rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
          cases a ⟨r, Nat.lt_succ_self r⟩ <;> cases b ⟨r, Nat.lt_succ_self r⟩ <;>
          dsimp only [bitNat] at h1 ⊢ <;>
          simp only [Bool.xor_false, Bool.xor_true, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
          omega
      exact hgen n u x
    apply Quotient.sound; change QRat.equiv _ _; unfold QRat.equiv; dsimp only
    rw [Int.natCast_mul, Int.neg_mul, ← hwt_xor]
    have hsub_add : ∀ a b c : Int, (a * c + -(b * c)) * c = (a - b) * (c * c) := by
      intro a b c
      rw [← Int.sub_eq_add_neg, ← Int.sub_mul]; ac_rfl
    exact hsub_add (wt (xorVec u x) : Int) (wt u : Int) ((2 ^ (p + 1) : Nat) : Int)
  constructor
  · intro hpres
    have hC2 : ∀ x, Q.C2.InCode x → 2 ^ (p + 1) ∣ wt x := fun x hx => by
      have h0 := hpres (zeroVec n) Q.C1.zero_inCode x hx
      rw [hsub_wt] at h0
      have hand0 : wt (andVec (zeroVec n) x) = 0 := by
        have heq : andVec (zeroVec n) x = zeroVec n := funext fun _ => rfl
        rw [heq, wt_zero]
      rw [hand0] at h0
      have h1 : ((wt x : Int) - 2 * ((0 : Nat) : Int)) = (wt x : Int) := by omega
      rw [h1, qMk_isIntVal_iff] at h0
      rcases h0 with ⟨q, hq⟩
      have hq_nn : 0 ≤ q := Classical.byContradiction fun hlt => by
        have : (0 : Int) ≤ (wt x : Int) := Int.natCast_nonneg _
        have hp : (0 : Int) < ((2 ^ (p + 1) : Nat) : Int) := Int.natCast_pos.mpr hpow_pos
        have : ((2 ^ (p + 1) : Nat) : Int) * (-q) ≥ ((2 ^ (p + 1) : Nat) : Int) * 1 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_neg, Int.mul_one] at this; omega
      refine ⟨q.toNat, ?_⟩
      have h2 : (((2 ^ (p + 1) * q.toNat : Nat) : Int)) = (wt x : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg hq_nn]; exact hq.symm
      exact Int.ofNat.inj h2.symm
    refine ⟨hC2, fun u hu x hx => ?_⟩
    have hux := hpres u hu x hx
    rw [hsub_wt, qMk_isIntVal_iff] at hux
    rcases hC2 x hx with ⟨a, ha⟩
    rcases hux with ⟨b, hb⟩
    have h2div : ((2 ^ (p + 1) : Nat) : Int) ∣ (2 * (wt (andVec u x) : Int)) := by
      refine ⟨(a : Int) - b, ?_⟩
      rw [Int.mul_sub, ← Int.natCast_mul, ← ha]; omega
    rcases h2div with ⟨c, hc⟩
    rw [Nat.pow_succ, Int.natCast_mul] at hc
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c] at hc
    have hmul : ((2 ^ p : Nat) : Int) * 2 * c = 2 * (((2 ^ p : Nat) : Int) * c) := by ac_rfl
    rw [hmul] at hc
    have hc' : (wt (andVec u x) : Int) = ((2 ^ p : Nat) : Int) * c := by omega
    have hc_nn : 0 ≤ c := Classical.byContradiction fun hlt => by
      have hp : (0 : Int) < ((2 ^ p : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
      have : ((2 ^ p : Nat) : Int) * (-c) ≥ ((2 ^ p : Nat) : Int) * 1 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_neg, Int.mul_one] at this; omega
    refine ⟨c.toNat, ?_⟩
    have h2 : (((2 ^ p * c.toNat : Nat) : Int)) = (wt (andVec u x) : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hc_nn]; exact hc'.symm
    exact Int.ofNat.inj h2.symm
  · rintro ⟨hC2, hand⟩ u hu x hx
    rw [hsub_wt, qMk_isIntVal_iff]
    rcases hC2 x hx with ⟨a, ha⟩
    rcases hand u hu x hx with ⟨b, hb⟩
    refine ⟨(a : Int) - (b : Int), ?_⟩
    rw [ha, hb, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c]
    have hmul : ((2 ^ p : Nat) : Int) * 2 * (b : Int) = 2 * (((2 ^ p : Nat) : Int) * (b : Int)) := by ac_rfl
    rw [hmul]

end CSSCode

end CSSDyadicGates
