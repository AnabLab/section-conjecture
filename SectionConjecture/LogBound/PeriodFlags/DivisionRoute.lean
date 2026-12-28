import SectionConjecture.LogBound.PeriodFlags.PathBlock

/-!
# Relative path labels from arithmetic squares for division

For #2720, relativepaths 23–53. In the raw boundary-first basis,
multiplication by the division order has first row (1, −z) modulo
that order. The sign is for a positive path to the division point
with logarithm (L − Ω z)/N. The integral representatives at the two
marks need not be related by the same choices of logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Matrix

variable {h : ℕ} {k : Type} [CommRing k]

/-- After reduction modulo the division order the pullback has image in
the boundary line. Its row is the signed path record. -/
def divisionRow (z : Fin h → k) : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) k :=
  Matrix.fromBlocks 1 (Matrix.of fun _ i => -z i) 0 0

/-- On the auxiliary family only preservation of the boundary column
is needed. The remaining columns drop out after reduction. -/
theorem division_square (T U : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) k)
    (z w : Fin h → k) (unit : U (.inl ()) (.inl ()) = 1)
    (sq : U * divisionRow z = divisionRow w * T) :
    z = (T.submatrix Sum.inr Sum.inr)ᵀ *ᵥ w + (fun j => -T (.inl ()) (.inr j)) := by
  funext j
  have eq := congrArg (fun M : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) k =>
    M (.inl ()) (.inr j)) sq
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, divisionRow,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq, mul_zero, Finset.sum_const_zero,
    add_zero, neg_mul, Finset.sum_neg_distrib] at eq
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply]
  simp only [unit, one_mul] at eq
  rw [neg_eq_iff_eq_neg.mp eq, neg_add_rev, neg_neg]
  simp_rw [mul_comm (w _)]

/-- The pullback on the relative basis along multiplication by the
division order. The lift of the path label is integral and the
absolute cohomology block is multiplication by the order. -/
def divisionPull (l : ℕ) (z : Fin h → ℤ) : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2] :=
  Matrix.fromBlocks 1 (Matrix.of fun _ i => -(z i : ℤ_[2])) 0
    ((2 ^ l : ℤ_[2]) • (1 : Matrix (Fin h) (Fin h) ℤ_[2]))

theorem divisionPull_reduce (l : ℕ) (z : Fin h → ℤ) :
    (divisionPull l z).map (PadicInt.toZModPow l) =
      divisionRow (fun i => (z i : ZMod (2 ^ l))) := by
  have zero : (2 : ZMod (2 ^ l)) ^ l = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ l)
  have two : PadicInt.toZModPow (p := 2) l 2 = 2 := by
    rw [← (one_add_one_eq_two : (1 : ℤ_[2]) + 1 = 2), map_add, map_one, one_add_one_eq_two]
  ext (i | i) (j | j) <;>
    simp [divisionPull, divisionRow, Matrix.one_apply, apply_ite, two, zero]

/-- Reduce a rational arithmetic square in integral frames. The two
integral labels need only represent the chosen records modulo the
division order. -/
theorem division_transport (l : ℕ)
    (T U : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2]) (z w : Fin h → ℤ)
    (unit : U (.inl ()) (.inl ()) = 1)
    (sq : let ι := algebraMap ℤ_[2] ℚ_[2]
          U.map ι * (divisionPull l z).map ι = (divisionPull l w).map ι * T.map ι) :
    let M := T.map (PadicInt.toZModPow l)
    (fun j => (z j : ZMod (2 ^ l))) =
      (M.submatrix Sum.inr Sum.inr)ᵀ *ᵥ (fun i => (w i : ZMod (2 ^ l))) +
        (fun j => -M (.inl ()) (.inr j)) := by
  have eq : U * divisionPull l z = divisionPull l w * T := by
    let ι := algebraMap ℤ_[2] ℚ_[2]
    apply Matrix.map_injective (f := ι) Subtype.val_injective
    change (U * divisionPull l z).map ι = (divisionPull l w * T).map ι
    rw [Matrix.map_mul, Matrix.map_mul]
    exact sq
  let σ := PadicInt.toZModPow (p := 2) l
  have red := congrArg (fun X => X.map σ) eq
  dsimp only [σ] at red
  rw [Matrix.map_mul, Matrix.map_mul, divisionPull_reduce, divisionPull_reduce] at red
  exact division_square _ _ _ _ (by simp [Matrix.map_apply, unit]) red

variable {A : Type} [AddCommGroup A] {Y : A} {l : ℕ}

/-- A division point and its two integral path labels, together with
a commuting arithmetic square for the division map. The auxiliary
matrix may depend on the division point. -/
def DivisionSquare (m n : PathCoordinates.Mark h (2 ^ l) Y)
    (T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2]) (v : Fin h → ZMod (2 ^ l)) : Prop :=
  ∃ (z w : Fin h → ℤ) (U : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2]),
    (fun i => (w i : ZMod (2 ^ l))) = v ∧
    m.point (fun i => (z i : ZMod (2 ^ l))) = n.point v ∧
    U (.inl ()) (.inl ()) = 1 ∧
    let ι := algebraMap ℤ_[2] ℚ_[2]
    U.map ι * (divisionPull l z).map ι = (divisionPull l w).map ι * T.map ι

/-- Compute a label in the transported marking from the reference label. -/
theorem DivisionSquare.point {m n : PathCoordinates.Mark h (2 ^ l) Y}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2]} {v : Fin h → ZMod (2 ^ l)}
    (q : DivisionSquare m n T v) :
    let M := T.map (PadicInt.toZModPow l)
    m.point ((M.submatrix Sum.inr Sum.inr)ᵀ *ᵥ v + (fun j => -M (.inl ()) (.inr j))) =
      n.point v := by
  obtain ⟨z, w, U, rfl, eq, unit, sq⟩ := q
  rw [division_transport l T U z w unit sq] at eq
  exact eq

/-- Only the chosen root and its translates by the marked basis
are needed, even when the final polynomial degree is large. -/
theorem PathPoints.of_division {m n : PathCoordinates.Mark h (2 ^ l) Y}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℤ_[2]}
    (base : DivisionSquare m n T 0)
    (cycles : ∀ i, DivisionSquare m n T (Pi.single i 1)) :
    PathPoints m n (T.map (PadicInt.toZModPow l)) where
  origin := by simpa only [Matrix.mulVec_zero, zero_add] using base.point
  basis i := by
    have eq := (cycles i).point
    dsimp only at eq
    rw [Matrix.mulVec_single_one] at eq
    simp only [sub_eq_add_neg]
    exact eq

end SectionConjecture.LogBound.PeriodFlags
