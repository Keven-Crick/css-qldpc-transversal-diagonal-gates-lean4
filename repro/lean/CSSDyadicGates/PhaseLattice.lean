import CSSDyadicGates.BinCode

/-!
# Abstract Phase Groups, Concrete `QRat`, CSS Phase-Constraint Lattice `Λ(C₁, C₂)`, and Coordinate Merging (`PhaseLattice`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib, zero floats).

Defines:
1. `PhaseGrp G`: any additive abelian group with injective integer embedding `ofInt : Int → G`
   (subsuming `ℚ`, `ℝ`, and `ℂ` simultaneously without importing real analysis!).
2. Concrete pure-`Init` rational numbers `QRat` (exact `(num : Int, den : Nat, den_pos : 0 < den)`
   with equivalence `QRat.Eq`, quotient `QVal := Quot QRat.Eq`, and exact `PhaseGrp QVal` instance!).
3. `CSSCode n k1 k2`: binary CSS code `C2 ⊆ C1 ⊆ F_2^n`, `DZGe d` (`d_Z ≥ d`), `Preserves`,
   `SameLogicalAction`, `IsDyadic`, and `LogicalPhaseDyadic`.
4. Inductive `InLattice Q : (Fin n → Int) → Prop` representing the exact integer lattice
   `Λ(C1, C2) = span_ℤ { x : x ∈ C2 } + span_ℤ { (u ⊕ x) - u : u ∈ C1, x ∈ C2 }`!
5. **Lattice Soundness (`inLattice_dot_isInt`, `dyadic_at_of_pow2_unit`):**
   If `2 ^ (p + 1) • e_j ∈ Λ(C1, C2)`, then for EVERY `PhaseGrp G` (including `ℝ`!) and EVERY
   preserving `α : Fin n → G`, `2 ^ (p + 1) • (α j) ∈ ℤ` (i.e. `θ_j ∈ (π / 2^p) ℤ`)!
6. **Coordinate-Merging Reduction (`exists_merged_reduction`):**
   For ANY CSS code `Q` (even with `d(C1^⊥) ≤ 2`!), merges identical-on-`C1` coordinate classes
   into a reduced code `Q_R` with `d(C1_R^⊥) ≥ 3`, preserving `k1, k2`, `d_Z ≥ 2`, `d_Z ≥ 3`,
   and lifting any dyadic angle vector `α_R` on `Q_R` back to `α'` on `Q` with the exact same
   logical action!
-/

namespace CSSDyadicGates

/-! ## Abstract Phase Group (`PhaseGrp`, injective `ℤ ↪ G`) -/

/-- Any additive abelian group `G` with an injective integer homomorphism `ofInt : Int → G`
(subsuming `ℚ`, `ℝ`, `ℂ` simultaneously without importing real analysis!). -/
structure PhaseGrp (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  ofInt : Int → G
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  ofInt_zero : ofInt 0 = zero
  ofInt_add : ∀ a b : Int, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_neg : ∀ a : Int, ofInt (-a) = neg (ofInt a)
  ofInt_inj : ∀ a b : Int, ofInt a = ofInt b → a = b

namespace PhaseGrp

variable {G : Type} (P : PhaseGrp G)

def sub (a b : G) : G := P.add a (P.neg b)

theorem add_zero (a : G) : P.add a P.zero = a := by rw [P.add_comm, P.zero_add]

theorem neg_add (a : G) : P.add (P.neg a) a = P.zero := by rw [P.add_comm, P.add_neg]

theorem add_left_cancel {a b c : G} (h : P.add a b = P.add a c) : b = c := by
  have h1 := congrArg (P.add (P.neg a)) h
  rw [← P.add_assoc, ← P.add_assoc, P.neg_add, P.zero_add, P.zero_add] at h1
  exact h1

theorem neg_unique {a b : G} (h : P.add a b = P.zero) : b = P.neg a :=
  P.add_left_cancel (a := a) (h.trans (P.add_neg a).symm)

theorem neg_zero : P.neg P.zero = P.zero := (P.neg_unique (P.zero_add P.zero)).symm

theorem neg_neg (a : G) : P.neg (P.neg a) = a := (P.neg_unique (P.neg_add a)).symm

theorem neg_add_dist (a b : G) : P.neg (P.add a b) = P.add (P.neg a) (P.neg b) := by
  symm; apply P.neg_unique
  rw [P.add_assoc a b, ← P.add_assoc b (P.neg a), P.add_comm b (P.neg a),
      P.add_assoc (P.neg a) b, ← P.add_assoc a, P.add_neg, P.add_neg, P.zero_add]

theorem ofInt_sub (a b : Int) : P.ofInt (a - b) = P.sub (P.ofInt a) (P.ofInt b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, P.ofInt_add, P.ofInt_neg]; rfl

def smulNat : Nat → G → G
  | 0, _ => P.zero
  | n + 1, x => P.add (smulNat n x) x

def smulInt : Int → G → G
  | Int.ofNat n, x => P.smulNat n x
  | Int.negSucc n, x => P.neg (P.smulNat (n + 1) x)

theorem smulNat_zero (x : G) : P.smulNat 0 x = P.zero := rfl
theorem smulNat_one (x : G) : P.smulNat 1 x = x := P.zero_add x

theorem smulNat_zero_vec (n : Nat) : P.smulNat n P.zero = P.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [smulNat]; rw [ih, P.zero_add]

theorem smulNat_add_left (a b : Nat) (x : G) :
    P.smulNat (a + b) x = P.add (P.smulNat a x) (P.smulNat b x) := by
  induction b with
  | zero => rw [Nat.add_zero]; change P.smulNat a x = P.add (P.smulNat a x) P.zero; rw [P.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]; change P.add (P.smulNat (a + b) x) x = P.add (P.smulNat a x) (P.add (P.smulNat b x) x)
    rw [ih, P.add_assoc]

theorem smulNat_add_right (n : Nat) (x y : G) :
    P.smulNat n (P.add x y) = P.add (P.smulNat n x) (P.smulNat n y) := by
  induction n with
  | zero => exact (P.zero_add P.zero).symm
  | succ n ih =>
    dsimp only [smulNat]; rw [ih]
    rw [P.add_assoc, ← P.add_assoc (P.smulNat n y) x, P.add_comm (P.smulNat n y) x,
        P.add_assoc x (P.smulNat n y), ← P.add_assoc]

theorem smulNat_neg (n : Nat) (x : G) : P.smulNat n (P.neg x) = P.neg (P.smulNat n x) := by
  induction n with
  | zero => exact P.neg_zero.symm
  | succ n ih => dsimp only [smulNat]; rw [ih, P.neg_add_dist]

theorem smulNat_mul (a b : Nat) (x : G) : P.smulNat (a * b) x = P.smulNat a (P.smulNat b x) := by
  induction a with
  | zero => simp [smulNat]
  | succ a ih =>
    rw [Nat.succ_mul, P.smulNat_add_left, ih]; rfl

theorem smulNat_ofInt (n : Nat) (z : Int) : P.smulNat n (P.ofInt z) = P.ofInt ((n : Int) * z) := by
  induction n with
  | zero => simp [smulNat, P.ofInt_zero]
  | succ n ih =>
    dsimp only [smulNat]; rw [ih, ← P.ofInt_add]
    congr 1; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem smulInt_zero (x : G) : P.smulInt 0 x = P.zero := rfl
theorem smulInt_one (x : G) : P.smulInt 1 x = x := P.zero_add x
theorem smulInt_neg_one (x : G) : P.smulInt (-1) x = P.neg x := by
  change P.neg (P.add P.zero x) = P.neg x; rw [P.zero_add]

theorem smulInt_zero_vec (k : Int) : P.smulInt k P.zero = P.zero := by
  cases k with
  | ofNat n => exact P.smulNat_zero_vec n
  | negSucc n => change P.neg (P.smulNat (n + 1) P.zero) = P.zero; rw [P.smulNat_zero_vec, P.neg_zero]

theorem smulInt_neg_left (k : Int) (x : G) : P.smulInt (-k) x = P.neg (P.smulInt k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact P.neg_zero.symm
    | succ _ => rfl
  | negSucc n =>
    change P.smulNat (n + 1) x = P.neg (P.neg (P.smulNat (n + 1) x))
    exact (P.neg_neg _).symm

theorem smulInt_neg_right (k : Int) (x : G) : P.smulInt k (P.neg x) = P.neg (P.smulInt k x) := by
  cases k with
  | ofNat n => exact P.smulNat_neg n x
  | negSucc n =>
    change P.neg (P.smulNat (n + 1) (P.neg x)) = P.neg (P.neg (P.smulNat (n + 1) x))
    rw [P.smulNat_neg]

theorem smulInt_add_right (k : Int) (x y : G) :
    P.smulInt k (P.add x y) = P.add (P.smulInt k x) (P.smulInt k y) := by
  cases k with
  | ofNat n => exact P.smulNat_add_right n x y
  | negSucc n =>
    change P.neg (P.smulNat (n + 1) (P.add x y)) = P.add (P.neg (P.smulNat (n + 1) x)) (P.neg (P.smulNat (n + 1) y))
    rw [P.smulNat_add_right, P.neg_add_dist]

theorem smulInt_add_left (a b : Int) (x : G) :
    P.smulInt (a + b) x = P.add (P.smulInt a x) (P.smulInt b x) := by
  have hsub_nat : ∀ u v : Nat, P.smulInt ((u : Int) - (v : Int)) x = P.sub (P.smulNat u x) (P.smulNat v x) := by
    intro u v
    by_cases h : v ≤ u
    · have h1 : (u : Int) - (v : Int) = Int.ofNat (u - v) := by rw [Int.ofNat_eq_natCast]; omega
      rw [h1]; change P.smulNat (u - v) x = P.sub (P.smulNat u x) (P.smulNat v x)
      apply P.add_left_cancel (a := P.smulNat v x)
      rw [← P.smulNat_add_left, Nat.add_sub_of_le h]
      unfold sub; rw [P.add_comm (P.smulNat v x), P.add_assoc, P.neg_add, P.add_zero]
    · have hlt : u < v := by omega
      have h1 : (u : Int) - (v : Int) = Int.negSucc (v - u - 1) := by rw [Int.negSucc_eq]; omega
      rw [h1]; change P.neg (P.smulNat (v - u - 1 + 1) x) = P.sub (P.smulNat u x) (P.smulNat v x)
      have heq : v - u - 1 + 1 = v - u := by omega
      rw [heq]
      apply P.add_left_cancel (a := P.smulNat v x)
      have hv : P.smulNat v x = P.add (P.smulNat u x) (P.smulNat (v - u) x) := by
        rw [← P.smulNat_add_left, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hL : P.add (P.smulNat v x) (P.neg (P.smulNat (v - u) x)) = P.smulNat u x := by
        rw [hv, P.add_assoc, P.add_neg, P.add_zero]
      have hR : P.add (P.smulNat v x) (P.sub (P.smulNat u x) (P.smulNat v x)) = P.smulNat u x := by
        unfold sub; rw [P.add_comm (P.smulNat u x), ← P.add_assoc, P.add_neg, P.zero_add]
      exact hL.trans hR.symm
  cases a with
  | ofNat u =>
    cases b with
    | ofNat v => exact P.smulNat_add_left u v x
    | negSucc v =>
      have h1 : Int.ofNat u + Int.negSucc v = (u : Int) - ((v + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1, hsub_nat u (v + 1)]; rfl
  | negSucc u =>
    cases b with
    | ofNat v =>
      have h1 : Int.negSucc u + Int.ofNat v = (v : Int) - ((u + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h1, hsub_nat v (u + 1)]; unfold sub; rw [P.add_comm]; rfl
    | negSucc v =>
      have h1 : Int.negSucc u + Int.negSucc v = Int.negSucc (u + v + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1]
      change P.neg (P.smulNat (u + v + 1 + 1) x) = P.add (P.neg (P.smulNat (u + 1) x)) (P.neg (P.smulNat (v + 1) x))
      have heq : u + v + 1 + 1 = (u + 1) + (v + 1) := by omega
      rw [heq, P.smulNat_add_left, P.neg_add_dist]

theorem smulInt_sub_left (a b : Int) (x : G) :
    P.smulInt (a - b) x = P.sub (P.smulInt a x) (P.smulInt b x) := by
  have h : a - b = a + (-b) := by omega
  rw [h, P.smulInt_add_left, P.smulInt_neg_left]; rfl

theorem smulInt_ofInt (k z : Int) : P.smulInt k (P.ofInt z) = P.ofInt (k * z) := by
  cases k with
  | ofNat n => exact P.smulNat_ofInt n z
  | negSucc n =>
    change P.neg (P.smulNat (n + 1) (P.ofInt z)) = P.ofInt (Int.negSucc n * z)
    rw [P.smulNat_ofInt, ← P.ofInt_neg]
    congr 1; rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]

/-- Finite sum over `Fin n` in `PhaseGrp G`. -/
def sum : (n : Nat) → (Fin n → G) → G
  | 0, _ => P.zero
  | n + 1, f => P.add (sum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem sum_congr {n : Nat} {f g : Fin n → G} (h : ∀ i, f i = g i) : P.sum n f = P.sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sum]; rw [ih (fun i => h i.castSucc), h]

theorem sum_zero (n : Nat) : P.sum n (fun _ => P.zero) = P.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sum]; rw [ih, P.zero_add]

theorem sum_add {n : Nat} (f g : Fin n → G) :
    P.sum n (fun i => P.add (f i) (g i)) = P.add (P.sum n f) (P.sum n g) := by
  induction n with
  | zero => exact (P.zero_add P.zero).symm
  | succ n ih =>
    dsimp only [sum]; rw [ih]
    rw [P.add_assoc, ← P.add_assoc (P.sum n (fun i => g i.castSucc)),
        P.add_comm (P.sum n (fun i => g i.castSucc)), P.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← P.add_assoc]

theorem sum_neg {n : Nat} (f : Fin n → G) :
    P.sum n (fun i => P.neg (f i)) = P.neg (P.sum n f) := by
  induction n with
  | zero => exact P.neg_zero.symm
  | succ n ih => dsimp only [sum]; rw [ih, P.neg_add_dist]

theorem sum_sub {n : Nat} (f g : Fin n → G) :
    P.sum n (fun i => P.sub (f i) (g i)) = P.sub (P.sum n f) (P.sum n g) := by
  unfold sub; rw [P.sum_add, P.sum_neg]

theorem sum_smulInt {n : Nat} (k : Int) (f : Fin n → G) :
    P.sum n (fun i => P.smulInt k (f i)) = P.smulInt k (P.sum n f) := by
  induction n with
  | zero => exact (P.smulInt_zero_vec k).symm
  | succ n ih => dsimp only [sum]; rw [ih, P.smulInt_add_right]

theorem sum_ite_eq {n : Nat} (i0 : Fin n) (v : G) :
    P.sum n (fun i => if i = i0 then v else P.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    dsimp only [sum]
    by_cases hl : i0 = ⟨n, Nat.lt_succ_self n⟩
    · subst hl; simp only [↓reduceIte]
      have hz : P.sum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v else P.zero) = P.zero := by
        rw [P.sum_congr (g := fun _ => P.zero) (fun i => by
          have hne : i.castSucc ≠ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := fun h => by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp only [hne, ↓reduceIte]), P.sum_zero]
      rw [hz, P.zero_add]
    · have hlt : i0.val < n := by have hne : i0.val ≠ n := fun h => hl (Fin.ext h); have := i0.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 := fun h => hl h.symm
      simp only [hne_last, ↓reduceIte]
      have heq : P.sum n (fun i : Fin n => if i.castSucc = i0 then v else P.zero) =
                 P.sum n (fun i : Fin n => if i = ⟨i0.val, hlt⟩ then v else P.zero) :=
        P.sum_congr fun i => by
          by_cases hi : i = ⟨i0.val, hlt⟩
          · have h1 : i.castSucc = i0 := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hi); simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
          · have h1 : i.castSucc ≠ i0 := fun h => hi (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this)); simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
      rw [heq, ih ⟨i0.val, hlt⟩, P.add_zero]

/-- Dot product of a phase vector `α : Fin n → G` with an integer vector `v : Fin n → Int`. -/
def dotInt {n : Nat} (α : Fin n → G) (v : Fin n → Int) : G :=
  P.sum n (fun i => P.smulInt (v i) (α i))

/-- Dot product of a phase vector `α : Fin n → G` with a binary vector `v : BinVec n`. -/
def dotBin {n : Nat} (α : Fin n → G) (v : BinVec n) : G :=
  P.dotInt α (fun i => bitInt (v i))

theorem dotInt_zero {n : Nat} (α : Fin n → G) : P.dotInt α (fun _ => 0) = P.zero := by
  unfold dotInt; rw [P.sum_congr (fun _ => P.smulInt_zero _), P.sum_zero]

theorem dotInt_add {n : Nat} (α : Fin n → G) (v w : Fin n → Int) :
    P.dotInt α (fun i => v i + w i) = P.add (P.dotInt α v) (P.dotInt α w) := by
  unfold dotInt; rw [P.sum_congr (fun i => P.smulInt_add_left (v i) (w i) (α i)), P.sum_add]

theorem dotInt_neg {n : Nat} (α : Fin n → G) (v : Fin n → Int) :
    P.dotInt α (fun i => -v i) = P.neg (P.dotInt α v) := by
  unfold dotInt; rw [P.sum_congr (fun i => P.smulInt_neg_left (v i) (α i)), P.sum_neg]

theorem dotInt_sub {n : Nat} (α : Fin n → G) (v w : Fin n → Int) :
    P.dotInt α (fun i => v i - w i) = P.sub (P.dotInt α v) (P.dotInt α w) := by
  unfold dotInt; rw [P.sum_congr (fun i => P.smulInt_sub_left (v i) (w i) (α i)), P.sum_sub]

theorem dotInt_unit {n : Nat} (α : Fin n → G) (j : Fin n) (c : Int) :
    P.dotInt α (fun i => if i = j then c else 0) = P.smulInt c (α j) := by
  unfold dotInt
  rw [P.sum_congr (g := fun i => if i = j then P.smulInt c (α j) else P.zero) (fun i => by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte]; exact P.smulInt_zero _), P.sum_ite_eq]

def IsIntVal (x : G) : Prop := ∃ m : Int, x = P.ofInt m

theorem isIntVal_zero : P.IsIntVal P.zero := ⟨0, P.ofInt_zero.symm⟩

theorem isIntVal_add {x y : G} (hx : P.IsIntVal x) (hy : P.IsIntVal y) : P.IsIntVal (P.add x y) := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, (P.ofInt_add a b).symm⟩

theorem isIntVal_neg {x : G} (hx : P.IsIntVal x) : P.IsIntVal (P.neg x) := by
  rcases hx with ⟨a, rfl⟩; exact ⟨-a, (P.ofInt_neg a).symm⟩

theorem isIntVal_sub {x y : G} (hx : P.IsIntVal x) (hy : P.IsIntVal y) : P.IsIntVal (P.sub x y) :=
  P.isIntVal_add hx (P.isIntVal_neg hy)

theorem isIntVal_smulInt (k : Int) {x : G} (hx : P.IsIntVal x) : P.IsIntVal (P.smulInt k x) := by
  rcases hx with ⟨a, rfl⟩; exact ⟨k * a, P.smulInt_ofInt k a⟩

end PhaseGrp

/-! ## Concrete Pure-`Init` Rational Phase Group (`QRat` / `QVal`) -/

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRat.equiv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem qRat_equiv_refl (a : QRat) : QRat.equiv a a := rfl
private theorem qRat_equiv_symm {a b : QRat} (h : QRat.equiv a b) : QRat.equiv b a := h.symm
private theorem qRat_equiv_trans {a b c : QRat} (hab : QRat.equiv a b) (hbc : QRat.equiv b c) : QRat.equiv a c := by
  unfold QRat.equiv at hab hbc ⊢
  have hb_pos : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (by omega) h1

instance qRatSetoid : Setoid QRat where
  r := QRat.equiv
  iseqv := ⟨qRat_equiv_refl, qRat_equiv_symm, qRat_equiv_trans⟩

abbrev QVal := Quotient qRatSetoid

def qZero : QVal := Quotient.mk _ ⟨0, 1, by omega⟩
def qOfInt (z : Int) : QVal := Quotient.mk _ ⟨z, 1, by omega⟩
def qMk (n : Int) (d : Nat) (hd : 0 < d) : QVal := Quotient.mk _ ⟨n, d, hd⟩

private theorem qRat_add_respect (a1 a2 b1 b2 : QRat)
    (ha : QRat.equiv a1 a2) (hb : QRat.equiv b1 b2) :
    QRat.equiv
      ⟨a1.num * b1.den + b1.num * a1.den, a1.den * b1.den, Nat.mul_pos a1.den_pos b1.den_pos⟩
      ⟨a2.num * b2.den + b2.num * a2.den, a2.den * b2.den, Nat.mul_pos a2.den_pos b2.den_pos⟩ := by
  unfold QRat.equiv at ha hb ⊢
  dsimp only; rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    have t2 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    rw [t1, t2, ha]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have t1 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    have t2 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    rw [t1, t2, hb]
  rw [h1, h2]

def qAdd : QVal → QVal → QVal :=
  Quotient.lift₂
    (fun a b => Quotient.mk qRatSetoid ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩)
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (qRat_add_respect a1 a2 b1 b2 ha hb))

def qNeg : QVal → QVal :=
  Quotient.lift (fun a => Quotient.mk qRatSetoid ⟨-a.num, a.den, a.den_pos⟩)
    (fun a b hab => Quotient.sound (show QRat.equiv _ _ by
      have h : QRat.equiv a b := hab
      unfold QRat.equiv at h ⊢; dsimp only; rw [Int.neg_mul, Int.neg_mul, h]))

theorem qMk_eq_iff (a b : QRat) : (Quotient.mk qRatSetoid a : QVal) = Quotient.mk qRatSetoid b ↔ QRat.equiv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def qPhaseGrp : PhaseGrp QVal where
  zero := qZero
  add := qAdd
  neg := qNeg
  ofInt := qOfInt
  add_comm := fun x y => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm (b.den : Int) (a.den : Int), Int.add_comm]
  add_assoc := fun x y z => by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc]
  zero_add := fun x => by
    induction x using Quotient.ind with | _ a =>
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only; simp
  add_neg := fun x => by
    induction x using Quotient.ind with | _ a =>
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only; rw [Int.neg_mul]; omega
  ofInt_zero := rfl
  ofInt_add := fun a b => by
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only; simp
  ofInt_neg := fun _ => rfl
  ofInt_inj := fun a b h => by
    have he := (qMk_eq_iff ⟨a, 1, by omega⟩ ⟨b, 1, by omega⟩).mp h
    unfold QRat.equiv at he; dsimp only at he; omega

theorem qPhaseGrp_smulInt_qMk (k n : Int) (d : Nat) (hd : 0 < d) :
    qPhaseGrp.smulInt k (qMk n d hd) = qMk (k * n) d hd := by
  have hnat : ∀ m : Nat, qPhaseGrp.smulNat m (qMk n d hd) = qMk ((m : Int) * n) d hd := by
    intro m; induction m with
    | zero =>
      apply Quotient.sound; change QRat.equiv _ _
      unfold QRat.equiv; dsimp only; simp
    | succ m ih =>
      change qAdd (qPhaseGrp.smulNat m (qMk n d hd)) (qMk n d hd) = qMk (((m + 1 : Nat) : Int) * n) d hd
      rw [ih]; apply Quotient.sound; change QRat.equiv _ _
      unfold QRat.equiv; dsimp only
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      have h1 : (m : Int) * n * (d : Int) * (d : Int) = (m : Int) * n * ((d : Int) * (d : Int)) := by ac_rfl
      have h2 : n * (d : Int) * (d : Int) = n * ((d : Int) * (d : Int)) := by ac_rfl
      rw [h1, h2]
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    change qNeg (qPhaseGrp.smulNat (m + 1) (qMk n d hd)) = qMk (Int.negSucc m * n) d hd
    rw [hnat (m + 1)]; apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only
    simp only [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]

theorem qMk_isIntVal_iff (n : Int) (d : Nat) (hd : 0 < d) :
    qPhaseGrp.IsIntVal (qMk n d hd) ↔ (d : Int) ∣ n := by
  constructor
  · rintro ⟨m, hm⟩
    have he := (qMk_eq_iff ⟨n, d, hd⟩ ⟨m, 1, by omega⟩).mp hm
    unfold QRat.equiv at he; dsimp only at he
    rw [Int.natCast_one, Int.mul_one] at he
    exact ⟨m, by rw [Int.mul_comm]; exact he⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply Quotient.sound; change QRat.equiv _ _
    unfold QRat.equiv; dsimp only; rw [hm, Int.natCast_one, Int.mul_one, Int.mul_comm]

/-! ## Binary CSS Codes (`CSSCode`) & Exact Phase-Constraint Lattice `Λ(C₁, C₂)` -/

structure CSSCode (n k1 k2 : Nat) where
  C1 : BinCode n k1
  C2 : BinCode n k2
  sub : ∀ x, C2.InCode x → C1.InCode x

namespace CSSCode

/-- `d_Z(Q) ≥ d`: every nonzero vector `z ∈ C2^⊥ \ C1^⊥` has weight `≥ d`. -/
def DZGe {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (d : Nat) : Prop :=
  ∀ z : BinVec n, z ≠ zeroVec n →
    (∀ x, Q.C2.InCode x → dotMod2 z x = false) →
    (∃ u, Q.C1.InCode u ∧ dotMod2 z u = true) →
    d ≤ wt z

/-- `D_θ` (`α = θ / 2π`) preserves CSS code `Q` (Reddy–Kashyap `arXiv:2612.42545v1`, Lemma 15, eq. (7)). -/
def Preserves {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2) (α : Fin n → G) : Prop :=
  ∀ u, Q.C1.InCode u → ∀ x, Q.C2.InCode x →
    P.IsIntVal (P.sub (P.dotBin α (xorVec u x)) (P.dotBin α u))

/-- Two phase vectors realize the exact same logical diagonal gate on `Q` (same coset phases on `C1`). -/
def SameLogicalAction {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    (α α' : Fin n → G) : Prop :=
  ∀ u, Q.C1.InCode u → P.dotBin α' u = P.dotBin α u

/-- Every physical angle lies in `(π / 2^p) ℤ`, i.e., `2^(p + 1) • (α j) ∈ ℤ` for all `j`. -/
def IsDyadic {G : Type} (P : PhaseGrp G) {n : Nat} (p : Nat) (α : Fin n → G) : Prop :=
  ∀ j : Fin n, P.IsIntVal (P.smulNat (2 ^ (p + 1)) (α j))

/-- Every logical diagonal phase `α · y` (`y ∈ C1`) is a `2^(p + 1)`-th root of unity, i.e., `2^(p + 1) • (α · y) ∈ ℤ`. -/
def LogicalPhaseDyadic {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} (Q : CSSCode n k1 k2)
    (p : Nat) (α : Fin n → G) : Prop :=
  ∀ y, Q.C1.InCode y → P.IsIntVal (P.smulNat (2 ^ (p + 1)) (P.dotBin α y))

/-- **Exact Integer Phase-Constraint Lattice `Λ(C1, C2) ⊆ ℤ^n`:**
Generated over `ℤ` by `{(u ⊕ x) - u : u ∈ C1, x ∈ C2}`. -/
inductive InLattice {n k1 k2 : Nat} (Q : CSSCode n k1 k2) : (Fin n → Int) → Prop
  | zero : InLattice Q (fun _ => 0)
  | gen_step {u x : BinVec n} (hu : Q.C1.InCode u) (hx : Q.C2.InCode x) :
      InLattice Q (fun i => bitInt (xorVec u x i) - bitInt (u i))
  | add {v w : Fin n → Int} : InLattice Q v → InLattice Q w → InLattice Q (fun i => v i + w i)
  | neg {v : Fin n → Int} : InLattice Q v → InLattice Q (fun i => -v i)

theorem inLattice_sub {n k1 k2 : Nat} {Q : CSSCode n k1 k2} {v w : Fin n → Int}
    (hv : Q.InLattice v) (hw : Q.InLattice w) : Q.InLattice (fun i => v i - w i) := by
  have heq : (fun i => v i - w i) = (fun i => v i + (-w i)) := by funext i; omega
  rw [heq]; exact InLattice.add hv (InLattice.neg hw)

theorem inLattice_gen_C2 {n k1 k2 : Nat} {Q : CSSCode n k1 k2} {x : BinVec n}
    (hx : Q.C2.InCode x) : Q.InLattice (fun i => bitInt (x i)) := by
  have h := InLattice.gen_step (Q := Q) Q.C1.zero_inCode hx
  have heq : (fun i => bitInt (xorVec (zeroVec n) x i) - bitInt (zeroVec n i)) = (fun i => bitInt (x i)) := by
    funext i; rw [xorVec_zero_left]; cases x i <;> rfl
  rw [heq] at h; exact h

theorem inLattice_gen_two_and {n k1 k2 : Nat} {Q : CSSCode n k1 k2} {u x : BinVec n}
    (hu : Q.C1.InCode u) (hx : Q.C2.InCode x) :
    Q.InLattice (fun i => 2 * bitInt (andVec u x i)) := by
  have h1 := inLattice_gen_C2 (Q := Q) hx
  have h2 := InLattice.gen_step (Q := Q) hu hx
  have h3 := inLattice_sub h1 h2
  have heq : (fun i => bitInt (x i) - (bitInt (xorVec u x i) - bitInt (u i))) =
             (fun i => 2 * bitInt (andVec u x i)) := by
    funext i; unfold xorVec andVec; cases u i <;> cases x i <;> rfl
  rw [heq] at h3; exact h3

theorem inLattice_smulInt {n k1 k2 : Nat} {Q : CSSCode n k1 k2} (c : Int) {v : Fin n → Int}
    (hv : Q.InLattice v) : Q.InLattice (fun i => c * v i) := by
  have hnat : ∀ m : Nat, Q.InLattice (fun i => (m : Int) * v i) := by
    intro m; induction m with
    | zero =>
      have heq : (fun i => ((0 : Nat) : Int) * v i) = (fun _ => 0) := by funext i; simp
      rw [heq]; exact InLattice.zero
    | succ m ih =>
      have heq : (fun i => ((m + 1 : Nat) : Int) * v i) = (fun i => (m : Int) * v i + v i) := by
        funext i; rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [heq]; exact InLattice.add ih hv
  cases c with
  | ofNat m => exact hnat m
  | negSucc m =>
    have heq : (fun i => Int.negSucc m * v i) = (fun i => -(((m + 1 : Nat) : Int) * v i)) := by
      funext i; rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.natCast_one]
    rw [heq]; exact InLattice.neg (hnat (m + 1))

theorem inLattice_sumBin {n k1 k2 : Nat} {Q : CSSCode n k1 k2} :
    ∀ (m : Nat) (f : BinVec m → Fin n → Int),
      (∀ a, Q.InLattice (f a)) → Q.InLattice (fun i => sumBin m (fun a => f a i))
  | 0, _, hf => hf (fun i => Fin.elim0 i)
  | m + 1, f, hf =>
    InLattice.add
      (inLattice_sumBin m (fun a => f (snocBool a false)) (fun _ => hf _))
      (inLattice_sumBin m (fun a => f (snocBool a true)) (fun _ => hf _))

/-- **Fundamental Lattice Soundness (`inLattice_dot_isInt`):**
For EVERY `PhaseGrp G` (injective `ℤ ↪ G`, including `ℝ` and `ℚ`), EVERY preserving `α`, and EVERY
`v ∈ Λ(C1, C2)`, `α · v ∈ ℤ`! -/
theorem inLattice_dot_isInt {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} {Q : CSSCode n k1 k2}
    {α : Fin n → G} (hpres : Q.Preserves P α) {v : Fin n → Int} (hv : Q.InLattice v) :
    P.IsIntVal (P.dotInt α v) := by
  induction hv with
  | zero => rw [P.dotInt_zero]; exact P.isIntVal_zero
  | gen_step hu hx =>
    rw [P.dotInt_sub]; exact hpres _ hu _ hx
  | add _ _ ih1 ih2 => rw [P.dotInt_add]; exact P.isIntVal_add ih1 ih2
  | neg _ ih => rw [P.dotInt_neg]; exact P.isIntVal_neg ih

/-- **Master Dyadic Lifting Lemma (`dyadic_at_of_pow2_unit`):**
If `2 ^ m • e_j ∈ Λ(C1, C2)`, then for EVERY `PhaseGrp G` (including `ℝ`!) and EVERY preserving
`α : Fin n → G`, `2 ^ m • (α j) ∈ ℤ`! -/
theorem dyadic_at_of_pow2_unit {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat} {Q : CSSCode n k1 k2}
    {α : Fin n → G} (hpres : Q.Preserves P α) (j : Fin n) (m : Nat)
    (hlat : Q.InLattice (fun i => if i = j then ((2 ^ m : Nat) : Int) else 0)) :
    P.IsIntVal (P.smulNat (2 ^ m) (α j)) := by
  have h := Q.inLattice_dot_isInt P hpres hlat
  rw [P.dotInt_unit] at h; exact h

/-- If `IsDyadic P p α`, then every logical phase `α · y` (`y ∈ C1`) is ALSO dyadic at level `p`! -/
theorem logicalPhaseDyadic_of_isDyadic {G : Type} (P : PhaseGrp G) {n k1 k2 : Nat}
    (Q : CSSCode n k1 k2) {p : Nat} {α : Fin n → G} (hd : IsDyadic P p α) :
    Q.LogicalPhaseDyadic P p α := by
  intro y _
  unfold PhaseGrp.dotBin PhaseGrp.dotInt
  change P.IsIntVal (P.smulInt ((2 ^ (p + 1) : Nat) : Int) (P.sum n (fun i => P.smulInt (bitInt (y i)) (α i))))
  rw [← P.sum_smulInt]
  have hsum_int : ∀ (m : Nat) (f : Fin m → G), (∀ i, P.IsIntVal (f i)) → P.IsIntVal (P.sum m f) := by
    intro m; induction m with
    | zero => intro _ _; exact P.isIntVal_zero
    | succ m ihm => intro f hf; dsimp only [PhaseGrp.sum]; exact P.isIntVal_add (ihm _ fun i => hf i.castSucc) (hf _)
  apply hsum_int; intro i
  cases y i with
  | false =>
    change P.IsIntVal (P.smulInt ((2 ^ (p + 1) : Nat) : Int) (P.smulInt 0 (α i)))
    rw [P.smulInt_zero, P.smulInt_zero_vec]; exact P.isIntVal_zero
  | true =>
    change P.IsIntVal (P.smulInt ((2 ^ (p + 1) : Nat) : Int) (P.smulInt 1 (α i)))
    rw [P.smulInt_one]; exact hd i

/-! ## Coordinate-Merging Reduction (`exists_merged_reduction`) -/

/-- Decidable agreement of two coordinates `i, j` on all codewords of `C1` (checked on basis `C1.basis`). -/
def coordsAgree {n k1 : Nat} (C1 : BinCode n k1) (i j : Fin n) : Bool :=
  (finList k1).all (fun r => C1.basis r i == C1.basis r j)

def coordZero {n k1 : Nat} (C1 : BinCode n k1) (i : Fin n) : Bool :=
  (finList k1).all (fun r => !(C1.basis r i))

theorem coordsAgree_iff {n k1 : Nat} (C1 : BinCode n k1) (i j : Fin n) :
    coordsAgree C1 i j = true ↔ ∀ u, C1.InCode u → u i = u j := by
  unfold coordsAgree; constructor
  · intro h u ⟨a, ha⟩; subst ha
    unfold BinCode.encode
    exact xorFin_congr fun r => by
      have hr := beq_iff_eq.mp (List.all_eq_true.mp h r (mem_finList r))
      rw [hr]
  · intro hall
    refine List.all_eq_true.mpr fun r _ => beq_iff_eq.mpr (hall (C1.basis r) (C1.basis_inCode r))

theorem coordZero_iff {n k1 : Nat} (C1 : BinCode n k1) (i : Fin n) :
    coordZero C1 i = true ↔ ∀ u, C1.InCode u → u i = false := by
  unfold coordZero; constructor
  · intro h u ⟨a, ha⟩; subst ha
    unfold BinCode.encode
    rw [xorFin_congr (g := fun _ => false) (fun r => by
      have hr := List.all_eq_true.mp h r (mem_finList r)
      cases hb : C1.basis r i with | false => exact Bool.and_false _ | true => rw [hb] at hr; simp at hr), xorFin_false]
  · intro hall
    refine List.all_eq_true.mpr fun r _ => by
      rw [hall (C1.basis r) (C1.basis_inCode r)]; rfl

/-- **Exact Coordinate-Merging Reduction (`exists_merged_reduction`):**
For ANY `Q : CSSCode n k1 k2` (even when `d(C1^⊥) ≤ 2`!), there exists a reduced code
`Q_R : CSSCode m k1 k2` (with `m ≤ n`) and an injective map `rep : Fin m → Fin n` such that:
1. `Q_R.C1.DualDistGe 3` (all columns of `Q_R.C1` are nonzero and distinct!),
2. `Q.DZGe d → Q_R.DZGe d` (preserves `d_Z ≥ d` for ALL `d`!),
3. Any preserving `α : Fin n → G` induces a preserving `α_R : Fin m → G` on `Q_R` whose lift
   `α' : Fin n → G` (supported on `rep`) satisfies `SameLogicalAction P Q α α'` AND
   `IsDyadic P p α_R → IsDyadic P p α'`! -/
theorem exists_merged_reduction {n k1 k2 : Nat} (Q : CSSCode n k1 k2) :
    ∃ (m : Nat) (Q_R : CSSCode m k1 k2) (rep : Fin m → Fin n),
      (∀ a b, rep a = rep b → a = b) ∧
      Q_R.C1.DualDistGe 3 ∧
      (∀ d, Q.DZGe d → Q_R.DZGe d) ∧
      (∀ {G : Type} (P : PhaseGrp G) (α : Fin n → G),
        Q.Preserves P α →
        ∃ (α_R : Fin m → G) (α' : Fin n → G),
          Q_R.Preserves P α_R ∧
          Q.SameLogicalAction P α α' ∧
          (∀ p, IsDyadic P p α_R → IsDyadic P p α') ∧
          (∀ a, Q.C1.encode a = Q.C1.encode a) ∧
          (∀ a, P.dotBin α_R (Q_R.C1.encode a) = P.dotBin α (Q.C1.encode a))) := by
  -- Select the canonical representative for each active agreement class:
  -- `j` is canonical iff `¬ coordZero C1 j` and no `i < j` agrees with `j` on `C1`!
  let isRep : Fin n → Bool := fun j =>
    !(coordZero Q.C1 j) && (finList n).all (fun i => (!(i.val < j.val)) || !(coordsAgree Q.C1 i j))
  let reps : List (Fin n) := (finList n).filter isRep
  let m := reps.length
  let rep : Fin m → Fin n := fun idx => reps[idx.val]'idx.isLt
  have hreps_nd : reps.Nodup := (finList_nodup n).filter _
  have hrep_inj : ∀ a b : Fin m, rep a = rep b → a = b := fun a b he => by
    have hget : ∀ (l : List (Fin n)), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        l[i] = l[j] → i = j := by
      intro l; induction l with
      | nil => intro _ _ _ hi; simp at hi
      | cons x tl ihl =>
        intro hnd i j hi hj heq
        rcases List.nodup_cons.mp hnd with ⟨hnx, htl⟩
        cases i with
        | zero => cases j with
          | zero => rfl
          | succ j' => exfalso; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq; exact hnx (heq ▸ List.getElem_mem _)
        | succ i' => cases j with
          | zero => exfalso; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq; exact hnx (heq.symm ▸ List.getElem_mem _)
          | succ j' =>
            dsimp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ihl htl i' j' (by simp at hi; omega) (by simp at hj; omega) heq)
    exact Fin.ext (hget reps hreps_nd a.val b.val a.isLt b.isLt he)
  -- Every non-zero coordinate `i : Fin n` has a UNIQUE representative `rep idx` agreeing with `i` on `C1`!
  have hrep_props : ∀ idx : Fin m,
      coordZero Q.C1 (rep idx) = false ∧
      (∀ i : Fin n, i.val < (rep idx).val → coordsAgree Q.C1 i (rep idx) = false) := fun idx => by
    have hm : rep idx ∈ reps := List.getElem_mem idx.isLt
    have hp := (List.mem_filter.mp hm).2
    dsimp only [isRep] at hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    refine ⟨hp.1, fun i hilt => ?_⟩
    have h1 := List.all_eq_true.mp hp.2 i (mem_finList i)
    rcases Bool.or_eq_true _ _ |>.mp h1 with hnl | hna
    · simp [hilt] at hnl
    · cases hca : coordsAgree Q.C1 i (rep idx) with
      | false => rfl
      | true => rw [hca] at hna; exact (Bool.false_ne_true hna).elim
  have hex_rep : ∀ i : Fin n, coordZero Q.C1 i = false → ∃ idx : Fin m, coordsAgree Q.C1 (rep idx) i = true := by
    intro i hi
    -- Take the SMALLEST `j : Fin n` with `coordsAgree Q.C1 j i = true` (strong induction on `i.val`!)
    have hmin : ∀ (t : Nat) (ht : t < n), coordZero Q.C1 ⟨t, ht⟩ = false →
        ∃ idx : Fin m, coordsAgree Q.C1 (rep idx) ⟨t, ht⟩ = true := by
      intro t; induction t using Nat.strongRecOn with
      | ind t iht =>
        intro ht htz
        by_cases hprev : ∃ s : Fin n, s.val < t ∧ coordsAgree Q.C1 s ⟨t, ht⟩ = true
        · rcases hprev with ⟨s, hst, hsag⟩
          have hsz : coordZero Q.C1 s = false := by
            cases h : coordZero Q.C1 s with
            | false => rfl
            | true =>
              exfalso
              have hall : ∀ u, Q.C1.InCode u → u ⟨t, ht⟩ = false := fun u hu => by
                rw [← (coordsAgree_iff Q.C1 s ⟨t, ht⟩).mp hsag u hu]
                exact (coordZero_iff Q.C1 s).mp h u hu
              rw [(coordZero_iff Q.C1 ⟨t, ht⟩).mpr hall] at htz; exact Bool.false_ne_true htz.symm
          rcases iht s.val hst s.isLt hsz with ⟨idx, hidx⟩
          refine ⟨idx, (coordsAgree_iff Q.C1 _ _).mpr fun u hu => ?_⟩
          exact ((coordsAgree_iff Q.C1 _ _).mp hidx u hu).trans ((coordsAgree_iff Q.C1 _ _).mp hsag u hu)
        · -- `⟨t, ht⟩` IS its own canonical representative!
          have hir : isRep ⟨t, ht⟩ = true := by
            dsimp only [isRep]; rw [htz]; simp only [Bool.not_false, Bool.true_and]
            refine List.all_eq_true.mpr fun s _ => ?_
            by_cases hlt : s.val < t
            · refine Bool.or_eq_true _ _ |>.mpr (Or.inr ?_)
              cases hag : coordsAgree Q.C1 s ⟨t, ht⟩ with
              | false => rfl
              | true => exact absurd ⟨s, hlt, hag⟩ hprev
            · simp [hlt]
          have hmem : ⟨t, ht⟩ ∈ reps := List.mem_filter.mpr ⟨mem_finList _, hir⟩
          rcases List.getElem_of_mem hmem with ⟨idx, hidx_lt, hidx_eq⟩
          refine ⟨⟨idx, hidx_lt⟩, (coordsAgree_iff Q.C1 _ _).mpr fun u _ => ?_⟩
          change u (reps[idx]'hidx_lt) = u ⟨t, ht⟩; rw [hidx_eq]
    exact hmin i.val i.isLt hi
  have hrep_uniq : ∀ (a b : Fin m), coordsAgree Q.C1 (rep a) (rep b) = true → a = b := fun a b hag => by
    by_cases hlt : (rep a).val < (rep b).val
    · exfalso; have := (hrep_props b).2 (rep a) hlt; rw [this] at hag; exact Bool.false_ne_true hag
    · by_cases hgt : (rep b).val < (rep a).val
      · exfalso
        have hag' : coordsAgree Q.C1 (rep b) (rep a) = true :=
          (coordsAgree_iff Q.C1 _ _).mpr fun u hu => ((coordsAgree_iff Q.C1 _ _).mp hag u hu).symm
        have := (hrep_props a).2 (rep b) hgt; rw [this] at hag'; exact Bool.false_ne_true hag'
      · exact hrep_inj a b (Fin.ext (by omega))
  -- Define punctured code `Q_R : CSSCode m k1 k2`!
  let Q_R : CSSCode m k1 k2 := {
    C1 := { basis := fun r idx => Q.C1.basis r (rep idx) }
    C2 := { basis := fun r idx => Q.C2.basis r (rep idx) }
    sub := fun _ ⟨a, ha⟩ => by
      rcases Q.sub (Q.C2.encode a) ⟨a, rfl⟩ with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      funext idx; rw [← ha]
      exact congrFun hb (rep idx)
  }
  have hQR_C1_enc : ∀ (a : BinVec k1) (idx : Fin m), Q_R.C1.encode a idx = Q.C1.encode a (rep idx) := fun _ _ => rfl
  have hQR_C2_enc : ∀ (a : BinVec k2) (idx : Fin m), Q_R.C2.encode a idx = Q.C2.encode a (rep idx) := fun _ _ => rfl
  -- 1. Prove `Q_R.C1.DualDistGe 3`:
  have hQR_dual3 : Q_R.C1.DualDistGe 3 := by
    intro z hznz hzwt
    -- Weight of `z` is `1` or `2`!
    have hex1 : ∃ a : Fin m, z a = true := by
      by_cases h : ∃ a, z a = true
      · exact h
      · exfalso; apply hznz; funext a; cases hza : z a with | false => rfl | true => exact absurd ⟨a, hza⟩ h
    rcases hex1 with ⟨a, ha⟩
    by_cases hex2 : ∃ b : Fin m, b ≠ a ∧ z b = true
    · rcases hex2 with ⟨b, hba, hb⟩
      -- Since `wt z < 3`, `z` has ONLY `a` and `b` nonzero (`z = xorVec (unitVec a) (unitVec b)`)!
      have hz_eq : z = xorVec (unitVec a) (unitVec b) := by
        funext c
        by_cases hca : c = a
        · subst hca; unfold xorVec unitVec; rw [ha, beq_self_eq_true, beq_false_of_ne (fun h => hba h.symm)]; rfl
        · by_cases hcb : c = b
          · subst hcb; unfold xorVec unitVec; rw [hb, beq_self_eq_true, beq_false_of_ne hba]; rfl
          · unfold xorVec unitVec; rw [beq_false_of_ne hca, beq_false_of_ne hcb]
            cases hzc : z c with
            | false => rfl
            | true =>
              exfalso
              have := wt_ge_three (f := z) (fun h => hba h.symm) (fun h => hca h.symm) (fun h => hcb h.symm) ha hb hzc
              omega
      -- Since `a ≠ b`, `rep a` and `rep b` do NOT agree on `Q.C1`!
      have hdis : ∃ u, Q.C1.InCode u ∧ u (rep a) ≠ u (rep b) := by
        by_cases h : ∃ u, Q.C1.InCode u ∧ u (rep a) ≠ u (rep b)
        · exact h
        · exfalso
          have hag : coordsAgree Q.C1 (rep a) (rep b) = true :=
            (coordsAgree_iff Q.C1 _ _).mpr fun u hu => by
              by_cases he : u (rep a) = u (rep b); exact he; exact absurd ⟨u, hu, he⟩ h
          exact hba (hrep_uniq a b hag).symm
      rcases hdis with ⟨_, ⟨msg, rfl⟩, hne_ab⟩
      refine ⟨Q_R.C1.encode msg, ⟨msg, rfl⟩, ?_⟩
      rw [hz_eq, dotMod2_xor_left, dotMod2_unit_left, dotMod2_unit_left, hQR_C1_enc, hQR_C1_enc]
      cases h1 : Q.C1.encode msg (rep a) <;> cases h2 : Q.C1.encode msg (rep b) <;> simp [h1, h2] at hne_ab ⊢
    · -- `z = unitVec a`: since `coordZero Q.C1 (rep a) = false`, some `u ∈ Q.C1` has `u (rep a) = true`!
      have hz_eq : z = unitVec a := by
        funext c; unfold unitVec
        by_cases hca : c = a
        · subst hca; rw [ha, beq_self_eq_true]
        · rw [beq_false_of_ne hca]; cases hzc : z c with | false => rfl | true => exact absurd ⟨c, hca, hzc⟩ hex2
      have hnz : ∃ u, Q.C1.InCode u ∧ u (rep a) = true := by
        by_cases h : ∃ u, Q.C1.InCode u ∧ u (rep a) = true
        · exact h
        · exfalso
          have h0 : coordZero Q.C1 (rep a) = true := (coordZero_iff Q.C1 _).mpr fun u hu => by
            cases hua : u (rep a) with | false => rfl | true => exact absurd ⟨u, hu, hua⟩ h
          rw [(hrep_props a).1] at h0; exact Bool.false_ne_true h0
      rcases hnz with ⟨_, ⟨msg, rfl⟩, hma⟩
      refine ⟨Q_R.C1.encode msg, ⟨msg, rfl⟩, ?_⟩
      rw [hz_eq, dotMod2_unit_left, hQR_C1_enc]; exact hma
  -- 2. Prove `Q.DZGe d → Q_R.DZGe d` (lift any `z : BinVec m` to `zLift : BinVec n` supported on `rep` with `wt zLift = wt z`)!
  have hQR_dz : ∀ d, Q.DZGe d → Q_R.DZGe d := by
    intro d hdz z hznz hzC2 ⟨_, ⟨msg1, rfl⟩, hzC1⟩
    let zLift : BinVec n := fun i =>
      match (finList m).find? (fun idx => rep idx == i) with
      | some idx => z idx
      | none => false
    have hzLift_rep : ∀ idx : Fin m, zLift (rep idx) = z idx := fun idx => by
      dsimp only [zLift]
      cases hf : (finList m).find? (fun idx' => rep idx' == rep idx) with
      | none => exfalso; have := List.find?_eq_none.mp hf idx (mem_finList idx); simp at this
      | some idx' =>
        have hfs : (rep idx' == rep idx) = true := List.find?_some (p := fun x => rep x == rep idx) hf
        rw [hrep_inj idx' idx (beq_iff_eq.mp hfs)]
    have hzLift_out : ∀ i : Fin n, (∀ idx : Fin m, rep idx ≠ i) → zLift i = false := fun i hout => by
      dsimp only [zLift]
      cases hf : (finList m).find? (fun idx' => rep idx' == i) with
      | none => rfl
      | some idx' =>
        exfalso
        have hfs : (rep idx' == i) = true := List.find?_some (p := fun x => rep x == i) hf
        exact hout idx' (beq_iff_eq.mp hfs)
    have hdot_lift : ∀ v : BinVec n, dotMod2 zLift v = dotMod2 z (fun idx => v (rep idx)) := by
      intro v
      have hxor_fold : ∀ (r : Nat) (f : Fin r → Bool), xorFin r f = ((finList r).map f).foldl xor false := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro f; dsimp only [xorFin]; unfold finList
          rw [List.map_append, List.map_map, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihr (fun i => f i.castSucc)]; rfl
      -- Better: prove `dotMod2 zLift v = dotMod2 z (v ∘ rep)` by induction on `m` (peeling off `rep idx` one by one)!
      have hpeel : ∀ (S : List (Fin m)), S.Nodup →
          ∀ (w : BinVec n),
            (∀ i, w i = true → ∃ idx ∈ S, rep idx = i) →
            (∀ idx ∈ S, w (rep idx) = z idx) →
            dotMod2 w v = (S.map (fun idx => z idx && v (rep idx))).foldl xor false := by
        intro S; induction S with
        | nil =>
          intro _ w hw0 _
          have hwz : w = zeroVec n := by
            funext i; cases hwi : w i with | false => rfl | true => rcases hw0 i hwi with ⟨_, hm, _⟩; exact nomatch hm
          rw [hwz]; unfold dotMod2 zeroVec
          exact xorFin_false n
        | cons a tl ihtl =>
          intro hnd w hws hweq
          rcases List.nodup_cons.mp hnd with ⟨hna, htl_nd⟩
          let w' : BinVec n := fun i => if i = rep a then false else w i
          have hw_eq : w = xorVec w' (fun i => if i = rep a then z a else false) := by
            funext i; unfold xorVec w'
            by_cases hi : i = rep a
            · subst hi; simp only [↓reduceIte, Bool.false_xor]; exact hweq a (List.mem_cons_self ..)
            · simp only [hi, ↓reduceIte, Bool.xor_false]
          have hstep : dotMod2 (fun i => if i = rep a then z a else false) v = (z a && v (rep a)) := by
            unfold dotMod2
            rw [xorFin_congr (g := fun i => if i = rep a then z a && v (rep a) else false) (fun i => by
              by_cases hi : i = rep a; subst hi; simp; simp [hi]), xorFin_ite_eq]
          rw [hw_eq, dotMod2_xor_left, hstep]
          have hih := ihtl htl_nd w' (fun i hi => by
            dsimp only [w'] at hi
            by_cases hia : i = rep a
            · simp [hia] at hi
            · simp only [hia, ↓reduceIte] at hi
              rcases hws i hi with ⟨idx, hidx, hreq⟩
              rcases List.mem_cons.mp hidx with rfl | hidx'
              · exact absurd hreq.symm hia
              · exact ⟨idx, hidx', hreq⟩) (fun idx hidx => by
            dsimp only [w']
            have hne : rep idx ≠ rep a := fun h => hna (hrep_inj idx a h ▸ hidx)
            simp only [hne, ↓reduceIte]; exact hweq idx (List.mem_cons_of_mem a hidx))
          rw [hih, List.map_cons, List.foldl_cons]
          -- `xor (foldl xor false ls) b = foldl xor (xor false b) ls`!
          have hfold_comm : ∀ (ls : List Bool) (acc b : Bool),
              xor (ls.foldl xor acc) b = ls.foldl xor (xor acc b) := by
            intro ls; induction ls with
            | nil => intro _ _; rfl
            | cons x rest ihr =>
              intro acc b; simp only [List.foldl_cons]
              rw [ihr]; congr 1
              cases acc <;> cases x <;> cases b <;> rfl
          rw [hfold_comm]
      have hfl_nd : (finList m).Nodup := finList_nodup m
      rw [hpeel (finList m) hfl_nd zLift (fun i hi => by
        by_cases hex : ∃ idx : Fin m, rep idx = i
        · rcases hex with ⟨idx, hidx⟩; exact ⟨idx, mem_finList idx, hidx⟩
        · exfalso; rw [hzLift_out i (fun idx h => hex ⟨idx, h⟩)] at hi; exact Bool.false_ne_true hi)
        (fun idx _ => hzLift_rep idx)]
      unfold dotMod2; rw [hxor_fold]
    have hwt_lift : wt zLift = wt z := by
      have hwt_sum : ∀ (r : Nat) (f : Fin r → Bool), sumFinNat r (fun i => bitNat (f i)) = ((finList r).map (fun i => bitNat (f i))).sum := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro f; dsimp only [sumFinNat]; unfold finList
          rw [List.map_append, List.map_map, List.map_singleton, List.sum_append]
          change sumFinNat r (fun i => bitNat (f i.castSucc)) + bitNat (f ⟨r, Nat.lt_succ_self r⟩) =
                 (List.map (fun i : Fin r => bitNat (f i.castSucc)) (finList r)).sum + (bitNat (f ⟨r, Nat.lt_succ_self r⟩) + 0)
          rw [ihr (fun i => f i.castSucc)]; omega
      have hpeel_wt : ∀ (S : List (Fin m)), S.Nodup →
          ∀ (w : BinVec n),
            (∀ i, w i = true → ∃ idx ∈ S, rep idx = i) →
            (∀ idx ∈ S, w (rep idx) = z idx) →
            wt w = (S.map (fun idx => bitNat (z idx))).sum := by
        intro S; induction S with
        | nil =>
          intro _ w hw0 _
          have hwz : w = zeroVec n := by
            funext i; cases hwi : w i with | false => rfl | true => rcases hw0 i hwi with ⟨_, hm, _⟩; exact nomatch hm
          rw [hwz, wt_zero]; rfl
        | cons a tl ihtl =>
          intro hnd w hws hweq
          rcases List.nodup_cons.mp hnd with ⟨hna, htl_nd⟩
          let w' : BinVec n := fun i => if i = rep a then false else w i
          have hwt_split : wt w = wt w' + bitNat (z a) := by
            unfold wt
            have hadd : ∀ (r : Nat) (f g : Fin r → Nat), sumFinNat r (fun i => f i + g i) = sumFinNat r f + sumFinNat r g := by
              intro r f g; induction r with | zero => rfl | succ r ihr => dsimp only [sumFinNat]; rw [ihr]; omega
            have hite : ∀ (r : Nat) (i0 : Fin r) (v : Nat), sumFinNat r (fun i => if i = i0 then v else 0) = v := by
              intro r; induction r with
              | zero => intro i0; exact Fin.elim0 i0
              | succ r ihr =>
                intro i0 v; dsimp only [sumFinNat]
                by_cases hl : i0 = ⟨r, Nat.lt_succ_self r⟩
                · subst hl; simp only [↓reduceIte]
                  have hz : sumFinNat r (fun i : Fin r => if i.castSucc = ⟨r, Nat.lt_succ_self r⟩ then v else 0) = 0 := by
                    have h0 : ∀ s, sumFinNat s (fun _ => 0) = 0 := by intro s; induction s with | zero => rfl | succ s ihs => dsimp only [sumFinNat]; rw [ihs]
                    rw [sumFinNat_congr (g := fun _ => 0) (fun i => by
                      have hne : i.castSucc ≠ (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) := fun h => by have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
                      simp only [hne, ↓reduceIte]), h0]
                  rw [hz]; omega
                · have hlt : i0.val < r := by have hne : i0.val ≠ r := fun h => hl (Fin.ext h); have := i0.isLt; omega
                  have hne_l : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ i0 := fun h => hl h.symm
                  simp only [hne_l, ↓reduceIte]
                  have heq : sumFinNat r (fun i : Fin r => if i.castSucc = i0 then v else 0) =
                             sumFinNat r (fun i : Fin r => if i = ⟨i0.val, hlt⟩ then v else 0) :=
                    sumFinNat_congr fun i => by
                      by_cases hi : i = ⟨i0.val, hlt⟩
                      · have h1 : i.castSucc = i0 := Fin.ext (by rw [Fin.val_castSucc]; exact congrArg Fin.val hi); simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
                      · have h1 : i.castSucc ≠ i0 := fun h => hi (Fin.ext (by have := congrArg Fin.val h; rw [Fin.val_castSucc] at this; exact this)); simp only [h1, ↓reduceIte]; simp only [hi, ↓reduceIte]
                  rw [heq, ihr ⟨i0.val, hlt⟩]; omega
            rw [sumFinNat_congr (g := fun i => bitNat (w' i) + (if i = rep a then bitNat (z a) else 0)) (fun i => by
              dsimp only [w']
              by_cases hi : i = rep a
              · subst hi; simp only [↓reduceIte]; rw [hweq a (List.mem_cons_self ..)]
                change bitNat (z a) = 0 + bitNat (z a); omega
              · simp only [hi, ↓reduceIte]; omega), hadd, hite]
          have hih := ihtl htl_nd w' (fun i hi => by
            dsimp only [w'] at hi
            by_cases hia : i = rep a
            · simp [hia] at hi
            · simp only [hia, ↓reduceIte] at hi
              rcases hws i hi with ⟨idx, hidx, hreq⟩
              rcases List.mem_cons.mp hidx with rfl | hidx'
              · exact absurd hreq.symm hia
              · exact ⟨idx, hidx', hreq⟩) (fun idx hidx => by
            dsimp only [w']
            have hne : rep idx ≠ rep a := fun h => hna (hrep_inj idx a h ▸ hidx)
            simp only [hne, ↓reduceIte]; exact hweq idx (List.mem_cons_of_mem a hidx))
          rw [hwt_split, hih, List.map_cons, List.sum_cons]; omega
      have hfl_nd : (finList m).Nodup := finList_nodup m
      rw [hpeel_wt (finList m) hfl_nd zLift (fun i hi => by
        by_cases hex : ∃ idx : Fin m, rep idx = i
        · rcases hex with ⟨idx, hidx⟩; exact ⟨idx, mem_finList idx, hidx⟩
        · exfalso; rw [hzLift_out i (fun idx h => hex ⟨idx, h⟩)] at hi; exact Bool.false_ne_true hi)
        (fun idx _ => hzLift_rep idx)]
      exact (hwt_sum m z).symm
    have hzLift_nz : zLift ≠ zeroVec n := fun h => by
      apply hznz; funext idx; rw [← hzLift_rep idx, h]; rfl
    have hzLift_C2 : ∀ x, Q.C2.InCode x → dotMod2 zLift x = false := by
      rintro _ ⟨a, rfl⟩
      rw [hdot_lift]
      exact hzC2 (Q_R.C2.encode a) ⟨a, rfl⟩
    have hzLift_C1 : ∃ u, Q.C1.InCode u ∧ dotMod2 zLift u = true :=
      ⟨Q.C1.encode msg1, ⟨msg1, rfl⟩, by rw [hdot_lift]; exact hzC1⟩
    rw [← hwt_lift]
    exact hdz zLift hzLift_nz hzLift_C2 hzLift_C1
  -- 3. Merge `α` onto `rep`: `α_R idx := ∑_{i : coordsAgree (rep idx) i} α i`, and `α'` puts `α_R idx` at `rep idx` and `0` elsewhere!
  refine ⟨m, Q_R, rep, hrep_inj, hQR_dual3, hQR_dz, ?_⟩
  intro G P α hpres
  let α_R : Fin m → G := fun idx =>
    P.sum n (fun i => if coordsAgree Q.C1 (rep idx) i then α i else P.zero)
  let α' : Fin n → G := fun i =>
    match (finList m).find? (fun idx => rep idx == i) with
    | some idx => α_R idx
    | none => P.zero
  have hα'_rep : ∀ idx : Fin m, α' (rep idx) = α_R idx := fun idx => by
    dsimp only [α']
    cases hf : (finList m).find? (fun idx' => rep idx' == rep idx) with
    | none => exfalso; have := List.find?_eq_none.mp hf idx (mem_finList idx); simp at this
    | some idx' =>
      have hfs : (rep idx' == rep idx) = true := List.find?_some (p := fun x => rep x == rep idx) hf
      rw [hrep_inj idx' idx (beq_iff_eq.mp hfs)]
  have hα'_out : ∀ i : Fin n, (∀ idx : Fin m, rep idx ≠ i) → α' i = P.zero := fun i hout => by
    dsimp only [α']
    cases hf : (finList m).find? (fun idx' => rep idx' == i) with
    | none => rfl
    | some idx' =>
      exfalso
      have hfs : (rep idx' == i) = true := List.find?_some (p := fun x => rep x == i) hf
      exact hout idx' (beq_iff_eq.mp hfs)
  -- Key merging identity: for EVERY `u ∈ Q.C1`, `P.dotBin α_R (u ∘ rep) = P.dotBin α u` AND `P.dotBin α' u = P.dotBin α_R (u ∘ rep)`!
  have hmerge : ∀ u, Q.C1.InCode u → P.dotBin α_R (fun idx => u (rep idx)) = P.dotBin α u := by
    intro u hu
    unfold PhaseGrp.dotBin PhaseGrp.dotInt
    -- Expand `P.sum m (fun idx => smulInt (bitInt (u (rep idx))) (P.sum n ...))` and swap sums!
    have hterm : ∀ idx : Fin m, P.smulInt (bitInt (u (rep idx))) (α_R idx) =
        P.sum n (fun i => if coordsAgree Q.C1 (rep idx) i then P.smulInt (bitInt (u i)) (α i) else P.zero) := fun idx => by
      dsimp only [α_R]; rw [← P.sum_smulInt]
      apply P.sum_congr; intro i
      cases hag : coordsAgree Q.C1 (rep idx) i with
      | true =>
        simp only [↓reduceIte]
        rw [(coordsAgree_iff Q.C1 _ _).mp hag u hu]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; exact P.smulInt_zero_vec _
    rw [P.sum_congr hterm]
    -- Swap `P.sum m` and `P.sum n`!
    have hswap : ∀ (a b : Nat) (f : Fin a → Fin b → G),
        P.sum a (fun x => P.sum b (fun y => f x y)) = P.sum b (fun y => P.sum a (fun x => f x y)) := by
      intro a; induction a with
      | zero => intro b _; exact (P.sum_zero b).symm
      | succ a iha => intro b f; dsimp only [PhaseGrp.sum]; rw [iha b (fun x y => f x.castSucc y), ← P.sum_add]
    rw [hswap]
    apply P.sum_congr; intro i
    by_cases hiz : coordZero Q.C1 i = true
    · have hui : u i = false := (coordZero_iff Q.C1 i).mp hiz u hu
      have hz0 : P.smulInt (bitInt false) (α i) = P.zero := P.smulInt_zero (α i)
      rw [P.sum_congr (g := fun _ => P.zero) (fun _ => by rw [hui, hz0]; split <;> rfl), P.sum_zero]
      dsimp only; rw [hui, hz0]
    · have hif : coordZero Q.C1 i = false := Bool.eq_false_iff.mpr hiz
      rcases hex_rep i hif with ⟨idx0, hidx0⟩
      rw [P.sum_congr (g := fun idx => if idx = idx0 then P.smulInt (bitInt (u i)) (α i) else P.zero) (fun idx => by
        by_cases heq : idx = idx0
        · subst heq; simp only [hidx0, ↓reduceIte]
        · have hnot : coordsAgree Q.C1 (rep idx) i = false := by
            cases h : coordsAgree Q.C1 (rep idx) i with
            | false => rfl
            | true =>
              exfalso
              have htrans : coordsAgree Q.C1 (rep idx) (rep idx0) = true :=
                (coordsAgree_iff Q.C1 _ _).mpr fun v hv =>
                  ((coordsAgree_iff Q.C1 _ _).mp h v hv).trans ((coordsAgree_iff Q.C1 _ _).mp hidx0 v hv).symm
              exact heq (hrep_uniq idx idx0 htrans)
          simp only [heq, hnot, Bool.false_eq_true, ↓reduceIte]), P.sum_ite_eq]
  have hlift_dot : ∀ v : BinVec n, P.dotBin α' v = P.dotBin α_R (fun idx => v (rep idx)) := by
    intro v
    -- Peel `α'` supported on `rep` (same exact structure as `hpeel`!)
    unfold PhaseGrp.dotBin PhaseGrp.dotInt
    have hsum_fold : ∀ (r : Nat) (f : Fin r → G), P.sum r f = ((finList r).map f).foldl P.add P.zero := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ihr =>
        intro f; dsimp only [PhaseGrp.sum]; unfold finList
        rw [List.map_append, List.map_map, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ihr (fun i => f i.castSucc)]; rfl
    have hpeel : ∀ (S : List (Fin m)), S.Nodup →
        ∀ (β : Fin n → G),
          (∀ i, (∀ idx ∈ S, rep idx ≠ i) → β i = P.zero) →
          (∀ idx ∈ S, β (rep idx) = α_R idx) →
          P.sum n (fun i => P.smulInt (bitInt (v i)) (β i)) =
          (S.map (fun idx => P.smulInt (bitInt (v (rep idx))) (α_R idx))).foldl P.add P.zero := by
      intro S; induction S with
      | nil =>
        intro _ β hβ0 _
        rw [P.sum_congr (g := fun _ => P.zero) (fun i => by rw [hβ0 i (fun _ h => nomatch h), P.smulInt_zero_vec]), P.sum_zero]; rfl
      | cons a tl ihtl =>
        intro hnd β hβ0 hβeq
        rcases List.nodup_cons.mp hnd with ⟨hna, htl_nd⟩
        let β' : Fin n → G := fun i => if i = rep a then P.zero else β i
        have hspl : P.sum n (fun i => P.smulInt (bitInt (v i)) (β i)) =
            P.add (P.sum n (fun i => P.smulInt (bitInt (v i)) (β' i))) (P.smulInt (bitInt (v (rep a))) (α_R a)) := by
          rw [P.sum_congr (g := fun i => P.add (P.smulInt (bitInt (v i)) (β' i))
              (if i = rep a then P.smulInt (bitInt (v (rep a))) (α_R a) else P.zero)) (fun i => by
            dsimp only [β']
            by_cases hi : i = rep a
            · subst hi; simp only [↓reduceIte]; rw [P.smulInt_zero_vec, P.zero_add, hβeq a (List.mem_cons_self ..)]
            · simp only [hi, ↓reduceIte, P.add_zero]), P.sum_add, P.sum_ite_eq]
        have hih := ihtl htl_nd β' (fun i hi => by
          dsimp only [β']
          by_cases hia : i = rep a; simp [hia]
          simp only [hia, ↓reduceIte]
          exact hβ0 i (fun idx hidx => by rcases List.mem_cons.mp hidx with rfl | hidx'; exact fun h => hia h.symm; exact hi idx hidx'))
          (fun idx hidx => by
            dsimp only [β']
            have hne : rep idx ≠ rep a := fun h => hna (hrep_inj idx a h ▸ hidx)
            simp only [hne, ↓reduceIte]; exact hβeq idx (List.mem_cons_of_mem a hidx))
        rw [hspl, hih, List.map_cons, List.foldl_cons]
        have hfc : ∀ (ls : List G) (acc b : G), P.add (ls.foldl P.add acc) b = ls.foldl P.add (P.add acc b) := by
          intro ls; induction ls with
          | nil => intro _ _; rfl
          | cons x rest ihr => intro acc b; simp only [List.foldl_cons]; rw [ihr, P.add_assoc, P.add_comm x b, ← P.add_assoc]
        rw [hfc]
    have hfl_nd : (finList m).Nodup := finList_nodup m
    rw [hpeel (finList m) hfl_nd α' (fun i hi => hα'_out i (fun idx => hi idx (mem_finList idx)))
      (fun idx _ => hα'_rep idx), ← hsum_fold]
  refine ⟨α_R, α', ?_, ?_, ?_, fun _ => rfl, fun a => hmerge (Q.C1.encode a) ⟨a, rfl⟩⟩
  · -- `Q_R.Preserves P α_R`:
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have h1 := hmerge (xorVec (Q.C1.encode a) (Q.C2.encode b)) (Q.C1.xor_inCode ⟨a, rfl⟩ (Q.sub _ ⟨b, rfl⟩))
    have h2 := hmerge (Q.C1.encode a) ⟨a, rfl⟩
    change P.IsIntVal (P.sub (P.dotBin α_R (fun idx => xorVec (Q.C1.encode a) (Q.C2.encode b) (rep idx)))
                             (P.dotBin α_R (fun idx => Q.C1.encode a (rep idx))))
    rw [h1, h2]
    exact hpres _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  · -- `Q.SameLogicalAction P α α'`:
    intro u hu; rw [hlift_dot u, hmerge u hu]
  · -- `IsDyadic P p α_R → IsDyadic P p α'`:
    intro p hd i
    by_cases hex : ∃ idx : Fin m, rep idx = i
    · rcases hex with ⟨idx, rfl⟩; rw [hα'_rep idx]; exact hd idx
    · rw [hα'_out i (fun idx h => hex ⟨idx, h⟩), P.smulNat_zero_vec]; exact P.isIntVal_zero

end CSSCode

end CSSDyadicGates
