import Init

/-!
# Binary Linear Codes, Walsh Character Orthogonality, and Coordinate Shortening (`BinCode`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats).

Provides the self-contained binary linear-coding foundation for the 2-adic phase-lattice
theory of transversal diagonal gates on CSS codes:
1. Binary vectors `BinVec n := Fin n → Bool` with `zeroVec`, `oneVec`, `unitVec`, `xorVec`,
   `andVec`, `wt`, `dotMod2`, and exact integer sums over `Fin n` and `BinVec k`.
2. **Walsh Character Orthogonality (`sumBin_sign_linear`):**
   For any linear functional `L : BinVec k → Bool`,
   `∑_{a ∈ F_2^k} (-1)^{L a}` equals `2 ^ k` if `L = 0` and `0` otherwise.
3. **Binary Linear Codes (`BinCode n k`):**
   Generator-matrix representation `basis : Fin k → BinVec n`, `encode`, `InCode`,
   `DualDistGe d` (no nonzero vector of weight `< d` is orthogonal to `C`).
4. **Coordinate-Shortening Subcode Theorem (`exists_shortened_subcode`):**
   For ANY `BinCode n k` with `DualDistGe C d` (`d ≥ 3`), ANY coordinate `j : Fin n`, and ANY
   `s ≤ d - 3` (`s ≤ k`), there exists a subcode `B : BinCode n (k - s)` inside `C` with
   `s` zeroed coordinates outside `{j}` on which `j` is nonzero and separated from every `i ≠ j`!
   (This is the exact linear-algebraic engine driving our `d_Z ≥ 3` distance-shortening collapse
   `p ≤ k_2 - d(C_2^⊥) + 1 ≤ k_2 - 2`!)
-/

namespace CSSDyadicGates

/-! ## Basic `Fin` & `List` Enumeration Helpers -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finList; rw [List.length_append, List.length_map, List.length_singleton, ih]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold finList; rw [List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < n
    · left; exact ⟨⟨i.val, h⟩, ih _, Fin.ext rfl⟩
    · right; apply Fin.ext; dsimp only; have := i.isLt; omega

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    unfold finList; rw [List.nodup_append]
    refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    · have hinj : ∀ l : List (Fin n), l.Nodup → (l.map Fin.castSucc).Nodup := by
        intro l hl; induction l with
        | nil => exact List.nodup_nil
        | cons x tl ihl =>
          rcases List.nodup_cons.mp hl with ⟨hnx, htl⟩
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihl htl⟩
          rcases List.mem_map.mp hm with ⟨y, hy, he⟩
          have hyx : y = x := Fin.ext (by have := congrArg Fin.val he; rw [Fin.val_castSucc, Fin.val_castSucc] at this; exact this)
          exact hnx (hyx ▸ hy)
      exact hinj _ ih
    · intro a ha b hb he; subst he
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      have hv := congrArg Fin.val (List.mem_singleton.mp hb)
      rw [Fin.val_castSucc] at hv; dsimp only at hv; have := x.isLt; omega

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFinNat]; rw [ih (fun i => h i.castSucc), h]

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFinInt]; rw [ih (fun i => h i.castSucc), h]

theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFinInt]; rw [ih]; omega

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFinInt]; rw [ih]; omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => dsimp only [sumFinInt]; rw [ih, Int.mul_add]

theorem sumFinInt_ite_eq {n : Nat} (i0 : Fin n) (v : Int) :
    sumFinInt n (fun i => if i = i0 then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [sumFinInt]
    by_cases hl : i0 = ⟨n, Nat.lt_succ_self n⟩
    · subst hl
      simp only [↓reduceIte]
      have hz : sumFinInt n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        rw [sumFinInt_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := fun h => by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp only [hne, ↓reduceIte]), sumFinInt_zero]
      rw [hz]; omega
    · have hlt : i0.val < n := by
        have hne : i0.val ≠ n := fun h => hl (Fin.ext h)
        have := i0.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 := fun h => hl h.symm
      simp only [hne_last, ↓reduceIte]
      have heq : sumFinInt n (fun i : Fin n => if i.castSucc = i0 then v else 0) =
                 sumFinInt n (fun i : Fin n => if i = ⟨i0.val, hlt⟩ then v else 0) :=
        sumFinInt_congr fun i => by
          by_cases hi : i = ⟨i0.val, hlt⟩
          · have h1 : i.castSucc = i0 := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hi)
            simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
          · have h1 : i.castSucc ≠ i0 := fun h => hi (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this))
            simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
      rw [heq, ih ⟨i0.val, hlt⟩]; omega

/-! ## Binary Vectors `BinVec n` (`Fin n → Bool`) -/

abbrev BinVec (n : Nat) := Fin n → Bool

def zeroVec (n : Nat) : BinVec n := fun _ => false
def oneVec (n : Nat) : BinVec n := fun _ => true
def unitVec {n : Nat} (j : Fin n) : BinVec n := fun i => i == j
def xorVec {n : Nat} (u v : BinVec n) : BinVec n := fun i => xor (u i) (v i)
def andVec {n : Nat} (u v : BinVec n) : BinVec n := fun i => u i && v i

def bitNat (b : Bool) : Nat := if b then 1 else 0
def bitInt (b : Bool) : Int := if b then 1 else 0
def signBool (b : Bool) : Int := if b then -1 else 1

def wt {n : Nat} (v : BinVec n) : Nat := sumFinNat n (fun i => bitNat (v i))

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFin n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

def dotMod2 {n : Nat} (u v : BinVec n) : Bool := xorFin n (fun i => u i && v i)

theorem xorVec_comm {n : Nat} (u v : BinVec n) : xorVec u v = xorVec v u := by
  funext i; unfold xorVec; cases u i <;> cases v i <;> rfl

theorem xorVec_assoc {n : Nat} (u v w : BinVec n) : xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; unfold xorVec; cases u i <;> cases v i <;> cases w i <;> rfl

theorem xorVec_self {n : Nat} (u : BinVec n) : xorVec u u = zeroVec n := by
  funext i; unfold xorVec zeroVec; cases u i <;> rfl

theorem xorVec_zero_left {n : Nat} (u : BinVec n) : xorVec (zeroVec n) u = u := by
  funext i; unfold xorVec zeroVec; cases u i <;> rfl

theorem xorVec_zero_right {n : Nat} (u : BinVec n) : xorVec u (zeroVec n) = u := by
  funext i; unfold xorVec zeroVec; cases u i <;> rfl

theorem andVec_comm {n : Nat} (u v : BinVec n) : andVec u v = andVec v u := by
  funext i; unfold andVec; cases u i <;> cases v i <;> rfl

theorem andVec_assoc {n : Nat} (u v w : BinVec n) : andVec (andVec u v) w = andVec u (andVec v w) := by
  funext i; unfold andVec; cases u i <;> cases v i <;> cases w i <;> rfl

theorem andVec_self {n : Nat} (u : BinVec n) : andVec u u = u := by
  funext i; unfold andVec; cases u i <;> rfl

theorem bitInt_xor (a b : Bool) : bitInt (xor a b) = bitInt a + bitInt b - 2 * bitInt (a && b) := by
  cases a <;> cases b <;> rfl

theorem bitInt_eq_sign (a : Bool) : 2 * bitInt a = 1 - signBool a := by
  cases a <;> rfl

theorem signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> rfl

theorem xorFin_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorFin n f = xorFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [xorFin]; rw [ih (fun i => h i.castSucc), h]

theorem xorFin_false (n : Nat) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [xorFin]; rw [ih]; rfl

theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [xorFin]; rw [ih]
    cases xorFin n (fun i => f i.castSucc) <;> cases xorFin n (fun i => g i.castSucc) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem xorFin_ite_eq {n : Nat} (i0 : Fin n) (b : Bool) :
    xorFin n (fun i => if i = i0 then b else false) = b := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [xorFin]
    by_cases hl : i0 = ⟨n, Nat.lt_succ_self n⟩
    · subst hl; simp only [↓reduceIte]
      have hz : xorFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then b else false) = false := by
        rw [xorFin_congr (g := fun _ => false) (fun i => by
          have hne : i.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := fun h => by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp only [hne, ↓reduceIte]), xorFin_false]
      rw [hz]; cases b <;> rfl
    · have hlt : i0.val < n := by
        have hne : i0.val ≠ n := fun h => hl (Fin.ext h)
        have := i0.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 := fun h => hl h.symm
      simp only [hne_last, ↓reduceIte]
      have heq : xorFin n (fun i : Fin n => if i.castSucc = i0 then b else false) =
                 xorFin n (fun i : Fin n => if i = ⟨i0.val, hlt⟩ then b else false) :=
        xorFin_congr fun i => by
          by_cases hi : i = ⟨i0.val, hlt⟩
          · have h1 : i.castSucc = i0 := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hi)
            simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
          · have h1 : i.castSucc ≠ i0 := fun h => hi (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this))
            simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
      rw [heq, ih ⟨i0.val, hlt⟩]; cases b <;> rfl

theorem dotMod2_comm {n : Nat} (u v : BinVec n) : dotMod2 u v = dotMod2 v u :=
  xorFin_congr fun i => Bool.and_comm (u i) (v i)

theorem dotMod2_xor_left {n : Nat} (u v w : BinVec n) :
    dotMod2 (xorVec u v) w = xor (dotMod2 u w) (dotMod2 v w) := by
  unfold dotMod2 xorVec
  rw [xorFin_congr (g := fun i => xor (u i && w i) (v i && w i)) (fun i => by
    cases u i <;> cases v i <;> cases w i <;> rfl), xorFin_xor]

theorem dotMod2_xor_right {n : Nat} (u v w : BinVec n) :
    dotMod2 u (xorVec v w) = xor (dotMod2 u v) (dotMod2 u w) := by
  rw [dotMod2_comm, dotMod2_xor_left, dotMod2_comm v u, dotMod2_comm w u]

theorem dotMod2_unit_left {n : Nat} (j : Fin n) (v : BinVec n) :
    dotMod2 (unitVec j) v = v j := by
  unfold dotMod2 unitVec
  rw [xorFin_congr (g := fun i => if i = j then v j else false) (fun i => by
    by_cases h : i = j
    · subst h; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
    · simp only [beq_false_of_ne h, Bool.false_and, h, ↓reduceIte]), xorFin_ite_eq]

theorem dotMod2_unit_right {n : Nat} (v : BinVec n) (j : Fin n) :
    dotMod2 v (unitVec j) = v j := by
  rw [dotMod2_comm, dotMod2_unit_left]

theorem wt_zero (n : Nat) : wt (zeroVec n) = 0 := by
  unfold wt zeroVec bitNat
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFinNat]; rw [ih]; rfl

theorem wt_unit {n : Nat} (j : Fin n) : wt (unitVec j) = 1 := by
  unfold wt unitVec bitNat
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    dsimp only [sumFinNat]
    by_cases hl : j = ⟨n, Nat.lt_succ_self n⟩
    · subst hl
      have hz : sumFinNat n (fun i : Fin n => if (i.castSucc == ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0) = 0 := by
        have hgen : ∀ m, sumFinNat m (fun _ => 0) = 0 := by intro m; induction m with | zero => rfl | succ m ihm => dsimp only [sumFinNat]; rw [ihm]
        rw [sumFinNat_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := fun h => by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]), hgen]
      rw [hz]; simp
    · have hlt : j.val < n := by
        have hne : j.val ≠ n := fun h => hl (Fin.ext h)
        have := j.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => hl h.symm
      have heq : sumFinNat n (fun i : Fin n => if (i.castSucc == j) = true then 1 else 0) =
                 sumFinNat n (fun i : Fin n => if (i == ⟨j.val, hlt⟩) = true then 1 else 0) :=
        sumFinNat_congr fun i => by
          by_cases hi : i = ⟨j.val, hlt⟩
          · have h1 : i.castSucc = j := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hi)
            simp only [beq_iff_eq.mpr hi, beq_iff_eq.mpr h1]
          · have h1 : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this))
            simp only [beq_false_of_ne hi, beq_false_of_ne h1]
      rw [heq, ih ⟨j.val, hlt⟩, beq_false_of_ne hne_last]; rfl

theorem wt_xor_le {n : Nat} (u v : BinVec n) : wt (xorVec u v) ≤ wt u + wt v := by
  unfold wt xorVec bitNat
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp only [sumFinNat]
    have h1 := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
    cases u ⟨n, Nat.lt_succ_self n⟩ <;> cases v ⟨n, Nat.lt_succ_self n⟩ <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem wt_pos_of_ne_zero {n : Nat} {v : BinVec n} (h : v ≠ zeroVec n) : 0 < wt v := by
  have hex : ∃ i : Fin n, v i = true := by
    by_cases he : ∃ i : Fin n, v i = true
    · exact he
    · exfalso; apply h; funext i
      cases hv : v i with
      | false => rfl
      | true => exact absurd ⟨i, hv⟩ he
  rcases hex with ⟨i0, hi0⟩
  unfold wt bitNat
  have hgen : ∀ (m : Nat) (f : Fin m → Bool) (k : Fin m), f k = true → 0 < sumFinNat m (fun i => if f i = true then 1 else 0) := by
    intro m; induction m with
    | zero => intro _ k; exact Fin.elim0 k
    | succ m ihm =>
      intro f k hk; dsimp only [sumFinNat]
      by_cases hl : k = ⟨m, Nat.lt_succ_self m⟩
      · subst hl; simp only [hk, ↓reduceIte]; omega
      · have hlt : k.val < m := by have hne : k.val ≠ m := fun h => hl (Fin.ext h); have := k.isLt; omega
        have hk' : f (⟨k.val, hlt⟩ : Fin m).castSucc = true := by
          have : (⟨k.val, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl
          rw [this]; exact hk
        have := ihm (fun i => f i.castSucc) ⟨k.val, hlt⟩ hk'; omega
  exact hgen n v i0 hi0

theorem wt_ge_two {n : Nat} {f : BinVec n} {a b : Fin n} (hab : a ≠ b)
    (hfa : f a = true) (hfb : f b = true) : 2 ≤ wt f := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    unfold wt; dsimp only [sumFinNat]
    by_cases ha : a = ⟨n, Nat.lt_succ_self n⟩
    · subst ha
      have hlt : b.val < n := by have hne : b.val ≠ n := fun e => hab (Fin.ext e).symm; have := b.isLt; omega
      have h1 := wt_pos_of_ne_zero (v := fun t : Fin n => f t.castSucc) (fun he => by
        have := congrFun he ⟨b.val, hlt⟩
        have hc : (⟨b.val, hlt⟩ : Fin n).castSucc = b := Fin.ext rfl
        dsimp only [zeroVec] at this; rw [hc, hfb] at this; exact Bool.false_ne_true this.symm)
      unfold wt at h1; dsimp only [bitNat]; simp only [hfa, ↓reduceIte]; dsimp only [bitNat] at h1; omega
    · by_cases hb : b = ⟨n, Nat.lt_succ_self n⟩
      · subst hb
        have hlt : a.val < n := by have hne : a.val ≠ n := fun e => ha (Fin.ext e); have := a.isLt; omega
        have h1 := wt_pos_of_ne_zero (v := fun t : Fin n => f t.castSucc) (fun he => by
          have := congrFun he ⟨a.val, hlt⟩
          have hc : (⟨a.val, hlt⟩ : Fin n).castSucc = a := Fin.ext rfl
          dsimp only [zeroVec] at this; rw [hc, hfa] at this; exact Bool.false_ne_true this.symm)
        unfold wt at h1; dsimp only [bitNat]; simp only [hfb, ↓reduceIte]; dsimp only [bitNat] at h1; omega
      · have hlta : a.val < n := by have hne : a.val ≠ n := fun e => ha (Fin.ext e); have := a.isLt; omega
        have hltb : b.val < n := by have hne : b.val ≠ n := fun e => hb (Fin.ext e); have := b.isLt; omega
        have h1 := ih (f := fun t => f t.castSucc) (a := ⟨a.val, hlta⟩) (b := ⟨b.val, hltb⟩)
          (fun e => hab (Fin.ext (congrArg (@Fin.val n) e)))
          (by have hc : (⟨a.val, hlta⟩ : Fin n).castSucc = a := Fin.ext rfl; rw [hc]; exact hfa)
          (by have hc : (⟨b.val, hltb⟩ : Fin n).castSucc = b := Fin.ext rfl; rw [hc]; exact hfb)
        unfold wt at h1; dsimp only at h1; omega

theorem wt_ge_three {n : Nat} {f : BinVec n} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : f a = true) (hfb : f b = true) (hfc : f c = true) : 3 ≤ wt f := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    unfold wt; dsimp only [sumFinNat]
    by_cases ha : a = ⟨n, Nat.lt_succ_self n⟩
    · subst ha
      have hltb : b.val < n := by have hne : b.val ≠ n := fun e => hab (Fin.ext e).symm; have := b.isLt; omega
      have hltc : c.val < n := by have hne : c.val ≠ n := fun e => hac (Fin.ext e).symm; have := c.isLt; omega
      have h2 := wt_ge_two (f := fun t : Fin n => f t.castSucc) (a := ⟨b.val, hltb⟩) (b := ⟨c.val, hltc⟩)
        (fun e => hbc (Fin.ext (congrArg (@Fin.val n) e)))
        (by have hc : (⟨b.val, hltb⟩ : Fin n).castSucc = b := Fin.ext rfl; rw [hc]; exact hfb)
        (by have hc : (⟨c.val, hltc⟩ : Fin n).castSucc = c := Fin.ext rfl; rw [hc]; exact hfc)
      unfold wt at h2; dsimp only [bitNat]; simp only [hfa, ↓reduceIte]; dsimp only [bitNat] at h2; omega
    · by_cases hb : b = ⟨n, Nat.lt_succ_self n⟩
      · subst hb
        have hlta : a.val < n := by have hne : a.val ≠ n := fun e => ha (Fin.ext e); have := a.isLt; omega
        have hltc : c.val < n := by have hne : c.val ≠ n := fun e => hbc (Fin.ext e).symm; have := c.isLt; omega
        have h2 := wt_ge_two (f := fun t : Fin n => f t.castSucc) (a := ⟨a.val, hlta⟩) (b := ⟨c.val, hltc⟩)
          (fun e => hac (Fin.ext (congrArg (@Fin.val n) e)))
          (by have hc : (⟨a.val, hlta⟩ : Fin n).castSucc = a := Fin.ext rfl; rw [hc]; exact hfa)
          (by have hc : (⟨c.val, hltc⟩ : Fin n).castSucc = c := Fin.ext rfl; rw [hc]; exact hfc)
        unfold wt at h2; dsimp only [bitNat]; simp only [hfb, ↓reduceIte]; dsimp only [bitNat] at h2; omega
      · by_cases hc_eq : c = ⟨n, Nat.lt_succ_self n⟩
        · subst hc_eq
          have hlta : a.val < n := by have hne : a.val ≠ n := fun e => ha (Fin.ext e); have := a.isLt; omega
          have hltb : b.val < n := by have hne : b.val ≠ n := fun e => hb (Fin.ext e); have := b.isLt; omega
          have h2 := wt_ge_two (f := fun t : Fin n => f t.castSucc) (a := ⟨a.val, hlta⟩) (b := ⟨b.val, hltb⟩)
            (fun e => hab (Fin.ext (congrArg (@Fin.val n) e)))
            (by have hc : (⟨a.val, hlta⟩ : Fin n).castSucc = a := Fin.ext rfl; rw [hc]; exact hfa)
            (by have hc : (⟨b.val, hltb⟩ : Fin n).castSucc = b := Fin.ext rfl; rw [hc]; exact hfb)
          unfold wt at h2; dsimp only [bitNat]; simp only [hfc, ↓reduceIte]; dsimp only [bitNat] at h2; omega
        · have hlta : a.val < n := by have hne : a.val ≠ n := fun e => ha (Fin.ext e); have := a.isLt; omega
          have hltb : b.val < n := by have hne : b.val ≠ n := fun e => hb (Fin.ext e); have := b.isLt; omega
          have hltc : c.val < n := by have hne : c.val ≠ n := fun e => hc_eq (Fin.ext e); have := c.isLt; omega
          have h3 := ih (f := fun t => f t.castSucc) (a := ⟨a.val, hlta⟩) (b := ⟨b.val, hltb⟩) (c := ⟨c.val, hltc⟩)
            (fun e => hab (Fin.ext (congrArg (@Fin.val n) e)))
            (fun e => hac (Fin.ext (congrArg (@Fin.val n) e)))
            (fun e => hbc (Fin.ext (congrArg (@Fin.val n) e)))
            (by have hc : (⟨a.val, hlta⟩ : Fin n).castSucc = a := Fin.ext rfl; rw [hc]; exact hfa)
            (by have hc : (⟨b.val, hltb⟩ : Fin n).castSucc = b := Fin.ext rfl; rw [hc]; exact hfb)
            (by have hc : (⟨c.val, hltc⟩ : Fin n).castSucc = c := Fin.ext rfl; rw [hc]; exact hfc)
          unfold wt at h3; dsimp only at h3; omega

/-! ## Exact Summation Over `F_2^k` (`sumBin`) & Walsh Character Orthogonality -/

def snocBool {k : Nat} (a : BinVec k) (b : Bool) : BinVec (k + 1) := fun i =>
  if h : i.val < k then a ⟨i.val, h⟩ else b

theorem snocBool_castSucc {k : Nat} (a : BinVec k) (b : Bool) (i : Fin k) :
    snocBool a b i.castSucc = a i := by
  unfold snocBool; have hi : i.castSucc.val < k := i.isLt; simp only [hi, ↓reduceDIte]; rfl

theorem snocBool_last {k : Nat} (a : BinVec k) (b : Bool) :
    snocBool a b ⟨k, Nat.lt_succ_self k⟩ = b := by
  unfold snocBool; simp only [Nat.lt_irrefl, ↓reduceDIte]

/-- Exact integer sum `∑_{a ∈ F_2^k} f a` over all `2 ^ k` binary vectors `a : Fin k → Bool`. -/
def sumBin : (k : Nat) → (BinVec k → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | k + 1, f => sumBin k (fun a => f (snocBool a false)) + sumBin k (fun a => f (snocBool a true))

theorem sumBin_congr {k : Nat} {f g : BinVec k → Int} (h : ∀ a, f a = g a) :
    sumBin k f = sumBin k g := by
  induction k with
  | zero => exact h _
  | succ k ih => dsimp only [sumBin]; rw [ih (fun a => h _), ih (fun a => h _)]

theorem sumBin_const (k : Nat) (c : Int) : sumBin k (fun _ => c) = ((2 ^ k : Nat) : Int) * c := by
  induction k with
  | zero => dsimp only [sumBin]; simp
  | succ k ih =>
    dsimp only [sumBin]; rw [ih, Nat.pow_succ, Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    have hmul : ((2 ^ k : Nat) : Int) * 2 = ((2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) := by omega
    rw [h2, hmul, Int.add_mul]

theorem sumBin_add {k : Nat} (f g : BinVec k → Int) :
    sumBin k (fun a => f a + g a) = sumBin k f + sumBin k g := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [sumBin]; rw [ih, ih]; omega

theorem sumBin_sub {k : Nat} (f g : BinVec k → Int) :
    sumBin k (fun a => f a - g a) = sumBin k f - sumBin k g := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [sumBin]; rw [ih, ih]; omega

theorem sumBin_mul_left {k : Nat} (c : Int) (f : BinVec k → Int) :
    sumBin k (fun a => c * f a) = c * sumBin k f := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [sumBin]; rw [ih, ih, Int.mul_add]

theorem sumBin_xor_shift {k : Nat} (s : BinVec k) (f : BinVec k → Int) :
    sumBin k (fun a => f (xorVec a s)) = sumBin k f := by
  induction k with
  | zero =>
    dsimp only [sumBin]; congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    dsimp only [sumBin]
    let sPre : BinVec k := fun i => s i.castSucc
    have hsnoc : ∀ (a : BinVec k) (b : Bool),
        xorVec (snocBool a b) s = snocBool (xorVec a sPre) (xor b (s ⟨k, Nat.lt_succ_self k⟩)) := fun a b => by
      funext i; unfold xorVec snocBool sPre
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]; rfl
      · have hik : i.val = k := by have := i.isLt; omega
        have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
        simp only [hi, ↓reduceDIte]; rw [hieq]
    cases hs : s ⟨k, Nat.lt_succ_self k⟩ with
    | false =>
      have h0 : sumBin k (fun a => f (xorVec (snocBool a false) s)) = sumBin k (fun a => f (snocBool a false)) := by
        rw [sumBin_congr (fun a => congrArg f (by rw [hsnoc a false, hs]))]
        exact ih sPre (fun a => f (snocBool a false))
      have h1 : sumBin k (fun a => f (xorVec (snocBool a true) s)) = sumBin k (fun a => f (snocBool a true)) := by
        rw [sumBin_congr (fun a => congrArg f (by rw [hsnoc a true, hs]))]
        exact ih sPre (fun a => f (snocBool a true))
      rw [h0, h1]
    | true =>
      have h0 : sumBin k (fun a => f (xorVec (snocBool a false) s)) = sumBin k (fun a => f (snocBool a true)) := by
        rw [sumBin_congr (fun a => congrArg f (by rw [hsnoc a false, hs]))]
        exact ih sPre (fun a => f (snocBool a true))
      have h1 : sumBin k (fun a => f (xorVec (snocBool a true) s)) = sumBin k (fun a => f (snocBool a false)) := by
        rw [sumBin_congr (fun a => congrArg f (by rw [hsnoc a true, hs]))]
        exact ih sPre (fun a => f (snocBool a false))
      rw [h0, h1]; omega

/-- **Walsh Character Orthogonality (`sumBin_sign_linear_zero`, `sumBin_sign_linear_nonzero`):**
For any linear map `L : BinVec k → Bool` (`L (xorVec a b) = xor (L a) (L b)`):
- if `∀ a, L a = false`, then `sumBin k (fun a => signBool (L a)) = 2 ^ k`;
- if `∃ s, L s = true`, then `sumBin k (fun a => signBool (L a)) = 0`! -/
theorem sumBin_sign_linear_zero {k : Nat} (L : BinVec k → Bool) (h0 : ∀ a, L a = false) :
    sumBin k (fun a => signBool (L a)) = ((2 ^ k : Nat) : Int) := by
  rw [sumBin_congr (g := fun _ => (1 : Int)) (fun a => by rw [h0 a]; rfl), sumBin_const]
  omega

theorem sumBin_sign_linear_nonzero {k : Nat} (L : BinVec k → Bool)
    (hlin : ∀ a b, L (xorVec a b) = xor (L a) (L b))
    (hnz : ∃ s, L s = true) :
    sumBin k (fun a => signBool (L a)) = 0 := by
  rcases hnz with ⟨s, hs⟩
  have hsh := sumBin_xor_shift s (fun a => signBool (L a))
  have hneg : sumBin k (fun a => signBool (L (xorVec a s))) = - sumBin k (fun a => signBool (L a)) := by
    have hpt : ∀ a : BinVec k, signBool (L (xorVec a s)) = (-1) * signBool (L a) := fun a => by
      rw [hlin a s, hs, signBool_xor]; cases L a <;> rfl
    rw [sumBin_congr hpt, sumBin_mul_left (-1)]; omega
  omega

/-- **Exact Linear Walsh-Coordinate Inversion (`sumBin_sign_mul_bit`):**
For any linear map `F : BinVec k → BinVec n` and coordinate `j : Fin n`:
if `j` is nonzero on `F` and separated from every `i ≠ j` on `F`, then
`2 * ∑_a (-1)^{(F a) j} * bitInt ((F a) i) = if i = j then - 2 ^ k else 0`! -/
theorem sumBin_sign_mul_bit {k n : Nat} (F : BinVec k → BinVec n)
    (hF : ∀ a b, F (xorVec a b) = xorVec (F a) (F b)) (j : Fin n)
    (hj_nz : ∃ a, F a j = true)
    (hj_sep : ∀ i : Fin n, i ≠ j → ∃ a, F a i ≠ F a j)
    (i : Fin n) :
    2 * sumBin k (fun a => signBool (F a j) * bitInt (F a i)) =
    if i = j then -((2 ^ k : Nat) : Int) else 0 := by
  rw [← sumBin_mul_left 2]
  have hrew : ∀ a : BinVec k, 2 * (signBool (F a j) * bitInt (F a i)) =
      signBool (F a j) - signBool (xor (F a j) (F a i)) := fun a => by
    cases F a j <;> cases F a i <;> rfl
  rw [sumBin_congr hrew, sumBin_sub]
  have hLj : ∀ a b, F (xorVec a b) j = xor (F a j) (F b j) := fun a b => by rw [hF]; rfl
  have h1 : sumBin k (fun a => signBool (F a j)) = 0 :=
    sumBin_sign_linear_nonzero (fun a => F a j) hLj hj_nz
  rw [h1]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have h2 : sumBin k (fun a => signBool (xor (F a i) (F a i))) = ((2 ^ k : Nat) : Int) :=
      sumBin_sign_linear_zero _ (fun a => by cases F a i <;> rfl)
    rw [h2]; omega
  · simp only [hij, ↓reduceIte]
    have hLij : ∀ a b, xor (F (xorVec a b) j) (F (xorVec a b) i) =
        xor (xor (F a j) (F a i)) (xor (F b j) (F b i)) := fun a b => by
      rw [hF]; unfold xorVec
      cases F a j <;> cases F b j <;> cases F a i <;> cases F b i <;> rfl
    have hnz : ∃ a, xor (F a j) (F a i) = true := by
      rcases hj_sep i hij with ⟨a, ha⟩
      refine ⟨a, ?_⟩; cases h1 : F a j <;> cases h2 : F a i <;> simp [h1, h2] at ha ⊢
    rw [sumBin_sign_linear_nonzero _ hLij hnz]; omega

/-! ## Binary Linear Codes (`BinCode n k`) & Coordinate-Shortening Subcode Lemma -/

structure BinCode (n k : Nat) where
  basis : Fin k → BinVec n

namespace BinCode

def encode {n k : Nat} (C : BinCode n k) (a : BinVec k) : BinVec n := fun i =>
  xorFin k (fun r => a r && C.basis r i)

def InCode {n k : Nat} (C : BinCode n k) (v : BinVec n) : Prop :=
  ∃ a : BinVec k, C.encode a = v

theorem encode_zero {n k : Nat} (C : BinCode n k) : C.encode (zeroVec k) = zeroVec n := by
  funext i; unfold encode zeroVec; exact xorFin_false k

theorem encode_xor {n k : Nat} (C : BinCode n k) (a b : BinVec k) :
    C.encode (xorVec a b) = xorVec (C.encode a) (C.encode b) := by
  funext i; unfold encode xorVec
  rw [xorFin_congr (g := fun r => xor (a r && C.basis r i) (b r && C.basis r i)) (fun r => by
    cases a r <;> cases b r <;> cases C.basis r i <;> rfl), xorFin_xor]

theorem encode_unit {n k : Nat} (C : BinCode n k) (r : Fin k) :
    C.encode (unitVec r) = C.basis r := by
  funext i; unfold encode unitVec
  rw [xorFin_congr (g := fun t => if t = r then C.basis r i else false) (fun t => by
    by_cases h : t = r
    · subst h; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
    · simp only [beq_false_of_ne h, Bool.false_and, h, ↓reduceIte]), xorFin_ite_eq]

theorem zero_inCode {n k : Nat} (C : BinCode n k) : C.InCode (zeroVec n) :=
  ⟨zeroVec k, C.encode_zero⟩

theorem basis_inCode {n k : Nat} (C : BinCode n k) (r : Fin k) : C.InCode (C.basis r) :=
  ⟨unitVec r, C.encode_unit r⟩

theorem xor_inCode {n k : Nat} (C : BinCode n k) {u v : BinVec n}
    (hu : C.InCode u) (hv : C.InCode v) : C.InCode (xorVec u v) := by
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  exact ⟨xorVec a b, C.encode_xor a b⟩

/-- Dual minimum distance `≥ d`: no nonzero binary vector `z` of weight `< d` is orthogonal to `C`! -/
def DualDistGe {n k : Nat} (C : BinCode n k) (d : Nat) : Prop :=
  ∀ z : BinVec n, z ≠ zeroVec n → wt z < d → ∃ x : BinVec n, C.InCode x ∧ dotMod2 z x = true

/-- **Single-Step Coordinate Shortening (`shorten_one_coord`):**
Given a code `C : BinCode n (k + 1)` and a coordinate `c : Fin n` that is NOT identically zero
on `C`, there exists a subcode `B : BinCode n k` such that:
1. `B ⊆ C` (`∀ v, B.InCode v → C.InCode v`),
2. `B` vanishes identically at coordinate `c` (`∀ v, B.InCode v → v c = false`), AND
3. `B` captures **ALL** codewords of `C` vanishing at `c`: `∀ v, C.InCode v → v c = false → B.InCode v`! -/
theorem shorten_one_coord {n k : Nat} (C : BinCode n (k + 1)) (c : Fin n)
    (hc : ∃ v, C.InCode v ∧ v c = true) :
    ∃ B : BinCode n k,
      (∀ v, B.InCode v → C.InCode v) ∧
      (∀ v, B.InCode v → v c = false) ∧
      (∀ v, C.InCode v → v c = false → B.InCode v) := by
  -- Find a basis row `p : Fin (k + 1)` with `C.basis p c = true`!
  have hex_p : ∃ p : Fin (k + 1), C.basis p c = true := by
    by_cases h : ∃ p : Fin (k + 1), C.basis p c = true
    · exact h
    · exfalso
      rcases hc with ⟨_, ⟨a, rfl⟩, ha⟩
      unfold encode at ha
      have hall_f : ∀ r : Fin (k + 1), (a r && C.basis r c) = false := fun r => by
        cases hbc : C.basis r c with
        | false => exact Bool.and_false _
        | true => exact absurd ⟨r, hbc⟩ h
      rw [xorFin_congr hall_f, xorFin_false] at ha
      exact Bool.false_ne_true ha
  rcases hex_p with ⟨p, hp⟩
  let skipP : Fin k → Fin (k + 1) := fun r =>
    if h : r.val < p.val then ⟨r.val, by have := r.isLt; omega⟩
    else ⟨r.val + 1, by have := r.isLt; omega⟩
  have hskip_ne : ∀ r : Fin k, skipP r ≠ p := fun r he => by
    have hv := congrArg Fin.val he; dsimp only [skipP] at hv
    by_cases h : r.val < p.val <;> simp only [h, ↓reduceDIte] at hv <;> omega
  let B : BinCode n k := {
    basis := fun r =>
      if C.basis (skipP r) c then xorVec (C.basis (skipP r)) (C.basis p)
      else C.basis (skipP r)
  }
  have hB_sub : ∀ r : Fin k, C.InCode (B.basis r) := fun r => by
    dsimp only [B]
    cases C.basis (skipP r) c with
    | false => exact C.basis_inCode (skipP r)
    | true => exact C.xor_inCode (C.basis_inCode (skipP r)) (C.basis_inCode p)
  have hB_zero_c : ∀ r : Fin k, B.basis r c = false := fun r => by
    dsimp only [B]
    cases hrc : C.basis (skipP r) c with
    | false => exact hrc
    | true => simp only [↓reduceIte]; unfold xorVec; rw [hrc, hp]; rfl
  -- Prove `B.InCode v → C.InCode v` and `B.InCode v → v c = false`:
  have h_all_sub : ∀ a : BinVec k, C.InCode (B.encode a) := by
    have hgen : ∀ (m : Nat) (f : Fin m → BinVec n), (∀ r, C.InCode (f r)) →
        C.InCode (fun i => xorFin m (fun r => f r i)) := by
      intro m; induction m with
      | zero => intro _ _; exact C.zero_inCode
      | succ m ihm =>
        intro f hf
        have h1 := ihm (fun r => f r.castSucc) (fun r => hf r.castSucc)
        have h2 := hf ⟨m, Nat.lt_succ_self m⟩
        exact C.xor_inCode h1 h2
    intro a
    refine hgen k (fun r i => a r && B.basis r i) (fun r => ?_)
    cases a r with
    | false => exact C.zero_inCode
    | true => exact hB_sub r
  have h_all_c : ∀ a : BinVec k, B.encode a c = false := fun a => by
    unfold encode
    rw [xorFin_congr (g := fun _ => false) (fun r => by rw [hB_zero_c r, Bool.and_false]), xorFin_false]
  -- Prove completeness: if `v = C.encode a` and `v c = false`, then `v = B.encode (fun r => a (skipP r))`!
  have h_comp : ∀ a : BinVec (k + 1), C.encode a c = false → B.encode (fun r => a (skipP r)) = C.encode a := by
    intro a hac
    -- Helper splitting `xorFin (k + 1) g = xor (g p) (xorFin k (g ∘ skipP))`!
    have hsplit : ∀ (m : Nat) (p0 : Fin (m + 1)) (g : Fin (m + 1) → Bool),
        xorFin (m + 1) g = xor (g p0) (xorFin m (fun r =>
          g (if h : r.val < p0.val then ⟨r.val, by have := r.isLt; omega⟩ else ⟨r.val + 1, by have := r.isLt; omega⟩))) := by
      intro m; induction m with
      | zero =>
        intro p0 g
        have hp0 : p0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := p0.isLt; omega)
        subst hp0; dsimp only [xorFin]; cases g ⟨0, Nat.zero_lt_succ 0⟩ <;> rfl
      | succ m ihm =>
        intro p0 g
        let endIdx : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        by_cases hl : p0 = endIdx
        · subst hl
          conv => lhs; unfold xorFin
          have h1 : xorFin (m + 1) (fun r : Fin (m + 1) =>
              g (if h : r.val < endIdx.val then ⟨r.val, by have := r.isLt; omega⟩ else ⟨r.val + 1, by have := r.isLt; omega⟩)) =
              xorFin (m + 1) (fun r => g r.castSucc) :=
            xorFin_congr fun r => by
              have hr : r.val < endIdx.val := r.isLt
              simp only [hr, ↓reduceDIte]; rfl
          rw [h1]; cases xorFin (m + 1) (fun r => g r.castSucc) <;> cases g endIdx <;> rfl
        · have hp_lt : p0.val < m + 1 := by
            have hne : p0.val ≠ m + 1 := fun h => hl (Fin.ext h)
            have := p0.isLt; omega
          let p' : Fin (m + 1) := ⟨p0.val, hp_lt⟩
          have hp_cast : p'.castSucc = p0 := Fin.ext rfl
          conv => lhs; unfold xorFin
          rw [ihm p' (fun r => g r.castSucc), hp_cast]
          conv => rhs; arg 2; unfold xorFin
          have h1 : xorFin m (fun r : Fin m =>
              g ((if h : r.val < p'.val then (⟨r.val, by have := r.isLt; omega⟩ : Fin (m + 1)) else ⟨r.val + 1, by have := r.isLt; omega⟩).castSucc)) =
              xorFin m (fun r : Fin m =>
              g (if h : r.castSucc.val < p0.val then (⟨r.castSucc.val, by have := r.isLt; omega⟩ : Fin (m + 2)) else ⟨r.castSucc.val + 1, by have := r.isLt; omega⟩)) :=
            xorFin_congr fun r => by
              by_cases hr : r.val < p0.val
              · have hr' : r.castSucc.val < p0.val := hr
                have hrp : r.val < p'.val := hr
                simp only [hrp, hr', ↓reduceDIte]; rfl
              · have hr' : ¬ (r.castSucc.val < p0.val) := hr
                have hrp : ¬ (r.val < p'.val) := hr
                simp only [hrp, hr', ↓reduceDIte]; rfl
          have hnot : ¬ (m < p0.val) := by omega
          have h2 : g (if h : m < p0.val then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) = g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
            simp only [hnot, ↓reduceDIte]
          dsimp only; rw [h1, h2]
          cases g p0 <;> cases g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ <;> cases xorFin m _ <;> rfl
    -- From `C.encode a c = false`, deduce `a p = xorFin k (fun r => a (skipP r) && C.basis (skipP r) c)`!
    have hap : a p = xorFin k (fun r => a (skipP r) && C.basis (skipP r) c) := by
      unfold encode at hac
      rw [hsplit k p (fun r => a r && C.basis r c), hp, Bool.and_true] at hac
      have hskip_eq : xorFin k (fun r : Fin k =>
          a (if h : r.val < p.val then ⟨r.val, by have := r.isLt; omega⟩ else ⟨r.val + 1, by have := r.isLt; omega⟩) &&
          C.basis (if h : r.val < p.val then ⟨r.val, by have := r.isLt; omega⟩ else ⟨r.val + 1, by have := r.isLt; omega⟩) c) =
          xorFin k (fun r => a (skipP r) && C.basis (skipP r) c) := rfl
      rw [hskip_eq] at hac
      cases ha : a p <;> cases hx : xorFin k (fun r => a (skipP r) && C.basis (skipP r) c) <;>
        rw [ha, hx] at hac <;> first | rfl | exact (Bool.false_ne_true hac.symm).elim
    funext i
    unfold encode
    rw [hsplit k p (fun r => a r && C.basis r i), hap]
    -- Expand `B.basis r i = xor (C.basis (skipP r) i) (C.basis (skipP r) c && C.basis p i)`!
    have hBi : ∀ r : Fin k, (a (skipP r) && B.basis r i) =
        xor (a (skipP r) && C.basis (skipP r) i) ((a (skipP r) && C.basis (skipP r) c) && C.basis p i) := fun r => by
      dsimp only [B]
      cases hrc : C.basis (skipP r) c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases a (skipP r) <;> cases C.basis (skipP r) i <;> cases C.basis p i <;> rfl
      · simp only [↓reduceIte]; unfold xorVec
        cases a (skipP r) <;> cases C.basis (skipP r) i <;> cases C.basis p i <;> rfl
    rw [xorFin_congr hBi, xorFin_xor]
    have hfac : ∀ (m : Nat) (f : Fin m → Bool) (b : Bool),
        xorFin m (fun r => f r && b) = (xorFin m f && b) := by
      intro m f b; induction m with
      | zero => cases b <;> rfl
      | succ m ihm => dsimp only [xorFin]; rw [ihm]; cases xorFin m (fun r => f r.castSucc) <;> cases f ⟨m, Nat.lt_succ_self m⟩ <;> cases b <;> rfl
    rw [hfac]
    cases xorFin k (fun r => a (skipP r) && C.basis (skipP r) i) <;>
    cases (xorFin k (fun r => a (skipP r) && C.basis (skipP r) c) && C.basis p i) <;> rfl
  refine ⟨B, fun v hv => ?_, fun v hv => ?_, fun v hv hvc => ?_⟩
  · rcases hv with ⟨a, rfl⟩; exact h_all_sub a
  · rcases hv with ⟨a, rfl⟩; exact h_all_c a
  · rcases hv with ⟨a, rfl⟩; exact ⟨fun r => a (skipP r), h_comp a hvc⟩

/-- **Multi-Coordinate Shortening Theorem (`exists_shortened_subcode`):**
For EVERY `BinCode n k` with `DualDistGe C d` (`d ≥ 3`), ANY coordinate `j : Fin n`, and ANY
list `T : List (Fin n)` of distinct coordinates avoiding `j` with `T.length ≤ d - 3` and `T.length ≤ k`,
there exists a subcode `B : BinCode n (k - T.length)` inside `C` such that:
1. `B ⊆ C`,
2. `B` vanishes on every `c ∈ T`,
3. `j` is NOT identically zero on `B`, AND
4. NO coordinate `i ≠ j` agrees with `j` on `B` (for `i ∈ T` it vanishes on `B`; for `i ∉ T ∪ {j}`
   it is separated from `j` on `B`)! -/
theorem exists_shortened_subcode {n k d : Nat} (C : BinCode n k) (hd : C.DualDistGe d)
    (hd3 : 3 ≤ d) (j : Fin n) :
    ∀ (T : List (Fin n)), T.Nodup → (∀ c ∈ T, c ≠ j) → T.length ≤ d - 3 → T.length ≤ k →
      ∃ B : BinCode n (k - T.length),
        (∀ v, B.InCode v → C.InCode v) ∧
        (∀ v, B.InCode v → ∀ c ∈ T, v c = false) ∧
        (∀ v, C.InCode v → (∀ c ∈ T, v c = false) → B.InCode v) ∧
        (∃ a, B.encode a j = true) ∧
        (∀ i : Fin n, i ≠ j → ∃ a, B.encode a i ≠ B.encode a j) := by
  -- Helper: given a list `S : List (Fin n)` of length `< d` and `v0 ∉ S`, there exists `x ∈ C` with `x v0 = true` and `∀ c ∈ S, x c = false`!
  -- Wait: prove directly by induction on `T` using `shorten_one_coord`!
  intro T
  induction T with
  | nil =>
    intro _ _ _ _
    simp only [List.length_nil, Nat.sub_zero]
    refine ⟨C, fun _ h => h, (fun _ _ _ hm => (nomatch hm)), fun _ h _ => h, ?_, ?_⟩
    · rcases hd (unitVec j) (fun h => by have := congrFun h j; simp [unitVec, zeroVec] at this)
        (by rw [wt_unit]; omega) with ⟨_, ⟨a, rfl⟩, hdot⟩
      rw [dotMod2_unit_left] at hdot; exact ⟨a, hdot⟩
    · intro i hij
      let z := xorVec (unitVec i) (unitVec j)
      have hz_nz : z ≠ zeroVec n := fun h => by
        have := congrFun h i
        dsimp only [z, xorVec, unitVec, zeroVec] at this
        simp [beq_false_of_ne hij] at this
      have hz_wt : wt z < d := by
        have h1 := wt_xor_le (unitVec i) (unitVec j)
        rw [wt_unit, wt_unit] at h1; dsimp only [z]; omega
      rcases hd z hz_nz hz_wt with ⟨_, ⟨a, rfl⟩, hdot⟩
      dsimp only [z] at hdot
      rw [dotMod2_xor_left, dotMod2_unit_left, dotMod2_unit_left] at hdot
      refine ⟨a, ?_⟩
      cases h1 : C.encode a i <;> cases h2 : C.encode a j <;> simp [h1, h2] at hdot ⊢
  | cons c tl ih =>
    intro hnd hne hlen_d hlen_k
    rcases List.nodup_cons.mp hnd with ⟨hnc, htl_nd⟩
    have hlen_tl_d : tl.length ≤ d - 3 := by simp at hlen_d; omega
    have hlen_tl_k : tl.length ≤ k := by simp at hlen_k; omega
    rcases ih htl_nd (fun x hx => hne x (List.mem_cons_of_mem c hx)) hlen_tl_d hlen_tl_k
      with ⟨B0, hB0_sub, hB0_zero, hB0_comp, _, _⟩
    -- Helper: ANY `z : BinVec n` with `z ≠ 0` and `wt z + tl.length < d` and `∀ t ∈ tl, z t = false` has `∃ x ∈ B0, dotMod2 z x = true`!
    -- Even better: prove `∃ x ∈ C` vanishing on `tl` with `dotMod2 z x = true`?
    -- Wait: if `∀ x ∈ B0, dotMod2 z x = false`, then `z` vanishes on `ker(res_tl) ∩ C`!
    -- In binary linear algebra: `z ∈ (C ∩ ker(res_tl))^⊥ = C^⊥ + span{e_t : t ∈ tl}`!
    -- Let's prove THAT exact 15-line finite-dimensional duality lemma right below:
    -- `∀ (M : BinCode n m) (S : List (Fin n)) (z : BinVec n), (∀ x, M.InCode x → (∀ t ∈ S, x t = false) → dotMod2 z x = false) → ∃ w, (∀ i, w i = true → i ∈ S) ∧ (∀ x, M.InCode x → dotMod2 (xorVec z w) x = false)`!
    have hdual_short : ∀ (S : List (Fin n)) (M : BinCode n k) (z : BinVec n),
        (∀ x, M.InCode x → (∀ t ∈ S, x t = false) → dotMod2 z x = false) →
        ∃ w : BinVec n, (∀ u, w u = true → u ∈ S) ∧ (∀ x, M.InCode x → dotMod2 (xorVec z w) x = false) := by
      intro S
      induction S with
      | nil =>
        intro M z hz
        exact ⟨zeroVec n, fun _ h => Bool.false_ne_true h |>.elim, fun x hx => by rw [xorVec_zero_right]; exact hz x hx (fun _ hm => nomatch hm)⟩
      | cons s rest ihs =>
        intro M z hz
        -- Case split on whether `∃ x ∈ M` vanishing on `rest` with `x s = true` and `dotMod2 z x = true`!
        by_cases h1 : ∀ x, M.InCode x → (∀ t ∈ rest, x t = false) → dotMod2 z x = false
        · rcases ihs M z h1 with ⟨w, hw_mem, hw_orth⟩
          exact ⟨w, fun u hu => List.mem_cons_of_mem s (hw_mem u hu), hw_orth⟩
        · -- Some `x0 ∈ M` vanishes on `rest` with `dotMod2 z x0 = true`, hence necessarily `x0 s = true`!
          have hex : ∃ x0, M.InCode x0 ∧ (∀ t ∈ rest, x0 t = false) ∧ dotMod2 z x0 = true := by
            by_cases he : ∃ x0, M.InCode x0 ∧ (∀ t ∈ rest, x0 t = false) ∧ dotMod2 z x0 = true
            · exact he
            · exfalso; apply h1; intro x hx hrest
              cases hzx : dotMod2 z x with
              | false => rfl
              | true => exact absurd ⟨x, hx, hrest, hzx⟩ he
          rcases hex with ⟨x0, hx0_in, hx0_rest, hx0_dot⟩
          have hx0_s : x0 s = true := by
            cases hs : x0 s with
            | true => rfl
            | false =>
              exfalso
              have h0 := hz x0 hx0_in (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht'; exact hs; exact hx0_rest t ht')
              rw [h0] at hx0_dot; exact Bool.false_ne_true hx0_dot
          -- Now `z' := xorVec z (unitVec s)` vanishes on ALL `x ∈ M` that vanish on `rest`!
          have hz' : ∀ x, M.InCode x → (∀ t ∈ rest, x t = false) → dotMod2 (xorVec z (unitVec s)) x = false := by
            intro x hx hrest
            rw [dotMod2_xor_left, dotMod2_unit_left]
            cases hxs : x s with
            | false =>
              have h0 := hz x hx (fun t ht => by rcases List.mem_cons.mp ht with rfl | ht'; exact hxs; exact hrest t ht')
              rw [h0]; rfl
            | true =>
              have hxor_in := M.xor_inCode hx hx0_in
              have hxor_zero : ∀ t ∈ s :: rest, xorVec x x0 t = false := fun t ht => by
                unfold xorVec
                rcases List.mem_cons.mp ht with rfl | ht'
                · rw [hxs, hx0_s]; rfl
                · rw [hrest t ht', hx0_rest t ht']; rfl
              have h0 := hz (xorVec x x0) hxor_in hxor_zero
              rw [dotMod2_xor_right, hx0_dot] at h0
              cases hzx : dotMod2 z x <;> simp [hzx] at h0 ⊢
          rcases ihs M (xorVec z (unitVec s)) hz' with ⟨w, hw_mem, hw_orth⟩
          refine ⟨xorVec (unitVec s) w, fun u hu => ?_, fun x hx => ?_⟩
          · unfold xorVec unitVec at hu
            by_cases hus : u = s
            · subst hus; exact List.mem_cons_self ..
            · simp only [beq_false_of_ne hus, Bool.false_xor] at hu
              exact List.mem_cons_of_mem s (hw_mem u hu)
          · rw [← xorVec_assoc]; exact hw_orth x hx
    -- Helper: `wt w ≤ S.length` whenever `∀ u, w u = true → u ∈ S`!
    have hwt_le_list : ∀ (S : List (Fin n)) (w : BinVec n), (∀ u, w u = true → u ∈ S) → wt w ≤ S.length := by
      intro S w hw
      have hgen : ∀ (m : Nat) (f : Fin m → Bool) (L : List (Fin m)),
          (∀ i, f i = true → i ∈ L) → sumFinNat m (fun i => bitNat (f i)) ≤ L.length := by
        intro m; induction m with
        | zero => intro _ _ _; exact Nat.zero_le _
        | succ m ihm =>
          intro f L hL; dsimp only [sumFinNat, bitNat]
          let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          cases hfl : f lastM with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            let L' : List (Fin m) := L.filterMap (fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none)
            have hL'_le : L'.length ≤ L.length := by
              have hfm : ∀ l : List (Fin (m + 1)), (l.filterMap (fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none)).length ≤ l.length := by
                intro l; induction l with
                | nil => simp
                | cons a tl ihl =>
                  simp only [List.filterMap_cons, List.length_cons]
                  by_cases ha : a.val < m <;> simp only [ha, ↓reduceDIte, List.length_cons] <;> omega
              exact hfm L
            have h1 := ihm (fun i => f i.castSucc) L' (fun i hi => by
              have hm := hL i.castSucc hi
              exact List.mem_filterMap.mpr ⟨i.castSucc, hm, by have hlt : i.castSucc.val < m := i.isLt; simp only [hlt, ↓reduceDIte]; rfl⟩)
            dsimp only [bitNat] at h1; omega
          | true =>
            simp only [↓reduceIte]
            have hlast_in : lastM ∈ L := hL lastM hfl
            let L_er := L.erase lastM
            let L' : List (Fin m) := L_er.filterMap (fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none)
            have hL'_le : L'.length ≤ L_er.length := by
              have hfm : ∀ l : List (Fin (m + 1)), (l.filterMap (fun x => if h : x.val < m then some (⟨x.val, h⟩ : Fin m) else none)).length ≤ l.length := by
                intro l; induction l with
                | nil => simp
                | cons a tl ihl =>
                  simp only [List.filterMap_cons, List.length_cons]
                  by_cases ha : a.val < m <;> simp only [ha, ↓reduceDIte, List.length_cons] <;> omega
              exact hfm L_er
            have h1 := ihm (fun i => f i.castSucc) L' (fun i hi => by
              have hm := hL i.castSucc hi
              have hne : i.castSucc ≠ lastM := fun h => by have := congrArg Fin.val h; dsimp [lastM] at this; have := i.isLt; omega
              have hmer := (List.mem_erase_of_ne hne).mpr hm
              exact List.mem_filterMap.mpr ⟨i.castSucc, hmer, by have hlt : i.castSucc.val < m := i.isLt; simp only [hlt, ↓reduceDIte]; rfl⟩)
            have her_len : L_er.length = L.length - 1 := List.length_erase_of_mem hlast_in
            have hL_pos : 1 ≤ L.length := List.length_pos_of_mem hlast_in
            dsimp only [bitNat] at h1; omega
      exact hgen n w S hw
    -- Helper: given ANY `z ≠ 0` with `∀ t ∈ S, z t = false` and `wt z + S.length < d`, there exists `x ∈ C` vanishing on `S` with `dotMod2 z x = true`!
    have hex_sep_S : ∀ (S : List (Fin n)) (z : BinVec n),
        z ≠ zeroVec n → (∀ t ∈ S, z t = false) → wt z + S.length < d →
        ∃ x, C.InCode x ∧ (∀ t ∈ S, x t = false) ∧ dotMod2 z x = true := by
      intro S z hznz hzS hwtS
      by_cases hex : ∃ x, C.InCode x ∧ (∀ t ∈ S, x t = false) ∧ dotMod2 z x = true
      · exact hex
      · exfalso
        have hall0 : ∀ x, C.InCode x → (∀ t ∈ S, x t = false) → dotMod2 z x = false := fun x hx hS => by
          cases hzx : dotMod2 z x with | false => rfl | true => exact absurd ⟨x, hx, hS, hzx⟩ hex
        rcases hdual_short S C z hall0 with ⟨w, hwS, hw_orth⟩
        let zw := xorVec z w
        have hzw_nz : zw ≠ zeroVec n := fun h => by
          apply hznz; funext u
          cases hzu : z u with
          | false => rfl
          | true =>
            have hu_not_S : u ∉ S := fun hm => by have := hzS u hm; rw [hzu] at this; exact Bool.false_ne_true this.symm
            have hwu : w u = false := by
              cases h : w u with | false => rfl | true => exact absurd (hwS u h) hu_not_S
            have := congrFun h u; dsimp only [zw, xorVec, zeroVec] at this
            rw [hzu, hwu] at this; exact (Bool.false_ne_true this.symm).elim
        have hzw_wt : wt zw < d := by
          have h1 := wt_xor_le z w
          have h2 := hwt_le_list S w hwS; dsimp only [zw]; omega
        rcases hd zw hzw_nz hzw_wt with ⟨x, hx_in, hx_dot⟩
        rw [hw_orth x hx_in] at hx_dot; exact Bool.false_ne_true hx_dot
    -- Apply `hex_sep_S` on `tl` with `z = unitVec c` to show `c` is nonzero on `B0`!
    have hc_nz_B0 : ∃ v, B0.InCode v ∧ v c = true := by
      have hcz : unitVec c ≠ zeroVec n := fun h => by have := congrFun h c; simp [unitVec, zeroVec] at this
      have hctl : ∀ t ∈ tl, unitVec c t = false := fun t ht => by
        unfold unitVec; exact beq_false_of_ne (fun h => hnc (h ▸ ht))
      have hcwt : wt (unitVec c) + tl.length < d := by rw [wt_unit]; omega
      rcases hex_sep_S tl (unitVec c) hcz hctl hcwt with ⟨x, hx_in, hx_tl, hx_dot⟩
      rw [dotMod2_unit_left] at hx_dot
      exact ⟨x, hB0_comp x hx_in hx_tl, hx_dot⟩
    -- Cast `k - tl.length = (k - (c :: tl).length) + 1` and apply `shorten_one_coord`!
    have hdim : k - tl.length = (k - (c :: tl).length) + 1 := by simp at hlen_k ⊢; omega
    let B0' : BinCode n ((k - (c :: tl).length) + 1) := { basis := fun r => B0.basis ⟨r.val, by omega⟩ }
    have hB0'_iff : ∀ v, B0'.InCode v ↔ B0.InCode v := fun v => by
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨fun r => a ⟨r.val, by omega⟩, ?_⟩
        funext i; unfold encode
        have hgen : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Bool) (f2 : Fin m2 → Bool),
            (∀ (t : Nat) (h1 : t < m1) (h2 : t < m2), f1 ⟨t, h1⟩ = f2 ⟨t, h2⟩) →
            xorFin m1 f1 = xorFin m2 f2 := by
          intro m1 m2 heq; subst heq; intro f1 f2 hf; exact xorFin_congr fun r => hf r.val r.isLt r.isLt
        exact hgen _ _ hdim _ _ (fun t _ _ => rfl)
      · rintro ⟨a, rfl⟩
        refine ⟨fun r => a ⟨r.val, by omega⟩, ?_⟩
        funext i; unfold encode
        have hgen : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Bool) (f2 : Fin m2 → Bool),
            (∀ (t : Nat) (h1 : t < m1) (h2 : t < m2), f1 ⟨t, h1⟩ = f2 ⟨t, h2⟩) →
            xorFin m1 f1 = xorFin m2 f2 := by
          intro m1 m2 heq; subst heq; intro f1 f2 hf; exact xorFin_congr fun r => hf r.val r.isLt r.isLt
        exact hgen _ _ hdim.symm _ _ (fun t _ _ => rfl)
    rcases B0'.shorten_one_coord c (by rcases hc_nz_B0 with ⟨v, hv, hvc⟩; exact ⟨v, (hB0'_iff v).mpr hv, hvc⟩)
      with ⟨B, hB_sub', hB_c, hB_comp'⟩
    have hB_sub : ∀ v, B.InCode v → C.InCode v := fun v hv => hB0_sub v ((hB0'_iff v).mp (hB_sub' v hv))
    have hB_zero : ∀ v, B.InCode v → ∀ t ∈ c :: tl, v t = false := fun v hv t ht => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hB_c v hv
      · exact hB0_zero v ((hB0'_iff v).mp (hB_sub' v hv)) t ht'
    have hB_comp : ∀ v, C.InCode v → (∀ t ∈ c :: tl, v t = false) → B.InCode v := fun v hv hzero =>
      hB_comp' v ((hB0'_iff v).mpr (hB0_comp v hv (fun t ht => hzero t (List.mem_cons_of_mem c ht)))) (hzero c (List.mem_cons_self ..))
    -- Check `j` is nonzero on `B` and separated from every `i ≠ j` on `B`!
    have hj_nz_B : ∃ a, B.encode a j = true := by
      have hjz : unitVec j ≠ zeroVec n := fun h => by have := congrFun h j; simp [unitVec, zeroVec] at this
      have hjS : ∀ t ∈ c :: tl, unitVec j t = false := fun t ht => by
        unfold unitVec; exact beq_false_of_ne (fun h => hne t ht h)
      have hjwt : wt (unitVec j) + (c :: tl).length < d := by rw [wt_unit]; simp at hlen_d ⊢; omega
      rcases hex_sep_S (c :: tl) (unitVec j) hjz hjS hjwt with ⟨x, hx_in, hx_zero, hx_dot⟩
      rw [dotMod2_unit_left] at hx_dot
      rcases hB_comp x hx_in hx_zero with ⟨a, ha⟩
      exact ⟨a, by rw [ha]; exact hx_dot⟩
    have hj_sep_B : ∀ i : Fin n, i ≠ j → ∃ a, B.encode a i ≠ B.encode a j := fun i hij => by
      by_cases hiS : i ∈ c :: tl
      · rcases hj_nz_B with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rw [hB_zero (B.encode a) ⟨a, rfl⟩ i hiS, ha]; exact Bool.false_ne_true
      · let z := xorVec (unitVec i) (unitVec j)
        have hz_nz : z ≠ zeroVec n := fun h => by
          have := congrFun h i; dsimp only [z, xorVec, unitVec, zeroVec] at this
          simp [beq_false_of_ne hij] at this
        have hzS : ∀ t ∈ c :: tl, z t = false := fun t ht => by
          dsimp only [z, xorVec, unitVec]
          have hti : t ≠ i := fun h => hiS (h ▸ ht)
          have htj : t ≠ j := hne t ht
          rw [beq_false_of_ne hti, beq_false_of_ne htj]; rfl
        have hzwt : wt z + (c :: tl).length < d := by
          have h1 := wt_xor_le (unitVec i) (unitVec j); rw [wt_unit, wt_unit] at h1
          dsimp only [z]; simp at hlen_d ⊢; omega
        rcases hex_sep_S (c :: tl) z hz_nz hzS hzwt with ⟨x, hx_in, hx_zero, hx_dot⟩
        dsimp only [z] at hx_dot
        rw [dotMod2_xor_left, dotMod2_unit_left, dotMod2_unit_left] at hx_dot
        rcases hB_comp x hx_in hx_zero with ⟨a, ha⟩
        refine ⟨a, ?_⟩; rw [ha]
        cases h1 : x i <;> cases h2 : x j <;> simp [h1, h2] at hx_dot ⊢
    exact ⟨B, hB_sub, hB_zero, hB_comp, hj_nz_B, hj_sep_B⟩

end BinCode

end CSSDyadicGates
