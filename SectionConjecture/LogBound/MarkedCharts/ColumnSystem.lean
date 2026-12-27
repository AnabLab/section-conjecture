import OAI.NumberTheory.Transcendence.Groups.RSys.Rect
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# Arithmetic transport in a fixed rational column basis

For #2720, trmark 7–31. A basis of the adjusted lattice need not
have the same index type as the initial marking, and its columns need
not admit an integral inverse. Change coordinates over the rationals,
then identify the integral matrices using the transport square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

section

variable {K : Type} [Field K] {C : Matrix I J K} {D : Matrix J I K}
    (left : D * C = 1) (right : C * D = 1)

omit [DecidableEq J] in
include right in
private lemma through_mul (a b : Matrix I I K) :
    D * a * C * (D * b * C) = D * (a * b) * C := by
  rw [Matrix.mul_assoc (D * a) C, ← Matrix.mul_assoc C, ← Matrix.mul_assoc C D,
    right, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D]

/-- The same transport written in the column basis. -/
private def through (left : D * C = 1) (right : C * D = 1) : GL I K →* GL J K where
  toFun g :=
    ⟨D * g.val * C, D * g.inv * C,
      by rw [through_mul right, g.val_inv, Matrix.mul_one, left],
      by rw [through_mul right, g.inv_val, Matrix.mul_one, left]⟩
  map_one' := by
    apply Units.ext
    change D * (1 : Matrix I I K) * C = 1
    rw [Matrix.mul_one, left]
  map_mul' a b := Units.ext (through_mul right a.val b.val).symm

end

variable {H : Hall} (X : ArithmeticSystem 2 H I)

/-- A rational change of marking exhibiting the specified integral
transport on every arithmetic path, including changes of Betti chart. -/
theorem system_of_columns (C : Matrix I J ℚ) (hc : Function.Bijective C.mulVec)
    (M : ∀ s t : H.Mark, H.Route (H.loc s) (H.loc t) → GL J ℤ_[2])
    (square : ∀ s t q, (X.tr s t q).val * C.map (algebraMap ℚ ℚ_[2]) =
      C.map (algebraMap ℚ ℚ_[2]) * (M s t q).val.map (algebraMap ℤ_[2] ℚ_[2])) :
    ∃ (Y : ArithmeticSystem 2 H J) (hY : Y.Integral), ∀ s t q, hY.trZ s t q = M s t q := by
  obtain ⟨D, left, right⟩ := exists_mat_inverse hc
  let i := algebraMap ℚ ℚ_[2]
  have li : D.map i * C.map i = 1 := by rw [← Matrix.map_mul, left, Matrix.map_one]
  have ri : C.map i * D.map i = 1 := by rw [← Matrix.map_mul, right, Matrix.map_one]
  let Y : ArithmeticSystem 2 H J := {
    tr := fun s t q => through li ri (X.tr s t q)
    shift := fun s t e => through left right (X.shift s t e)
    continuous_tr := by
      intro s t
      obtain ⟨hv, hi⟩ := Units.continuous_iff.mp (X.continuous_tr s t)
      exact Units.continuous_iff.mpr
        ⟨((continuous_const (y := D.map i)).matrix_mul hv).matrix_mul (continuous_const (y := C.map i)),
          ((continuous_const (y := D.map i)).matrix_mul hi).matrix_mul (continuous_const (y := C.map i))⟩
    tr_trans := by
      intro s t u q r
      rw [X.tr_trans s t u, map_mul]
    tr_sail := by
      intro s t q
      rw [X.tr_sail, map_one]
    tr_dock := by
      intro s t e
      rw [X.tr_dock]
      apply Units.ext
      change D.map i * (X.shift s t e).val.map i * C.map i =
        (D * (X.shift s t e).val * C).map i
      rw [Matrix.map_mul, Matrix.map_mul] }
  have lift (s t q) : GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (M s t q) = Y.tr s t q := by
    apply Units.ext
    change (M s t q).val.map (algebraMap ℤ_[2] ℚ_[2]) = D.map i * (X.tr s t q).val * C.map i
    rw [Matrix.mul_assoc, square, ← Matrix.mul_assoc, li, Matrix.one_mul]
  let hY : Y.Integral := fun s t q => ⟨M s t q, lift s t q⟩
  exact ⟨Y, hY, fun s t q => ArithmeticSystem.Integral.up_injective
    ((hY.up_trZ s t q).trans (lift s t q).symm)⟩

end SectionConjecture.LogBound.MarkedCharts
