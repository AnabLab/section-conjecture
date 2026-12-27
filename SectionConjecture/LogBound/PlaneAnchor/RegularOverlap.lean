import SectionConjecture.LogBound.CurveAnchor.Projection

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix

/-- The same rational marking change acts on two neighbouring logarithmic
sheets. It intertwines the residues and compares the regular matrices.
Only the first actual period needs to be invertible. -/
theorem regular_overlap {n : Type} [Fintype n] [DecidableEq n]
    (A D B : Matrix n n ℚ) (hA : A * A = 0) (hD : D * D = 0)
    (U V : Matrix n n ℂ) (z : ℂ)
    (unit : IsUnit ((1 + z • A.map (algebraMap ℚ ℂ)) * U))
    (h : ∀ w ∈ ({z, z + 1} : Set ℂ),
      B.map (algebraMap ℚ ℂ) * ((1 + w • A.map (algebraMap ℚ ℂ)) * U) =
        (1 + w • D.map (algebraMap ℚ ℂ)) * V) :
    B * A = D * B ∧ B.map (algebraMap ℚ ℂ) * U = V := by
  -- The nilpotence of `A` and `D` is not needed: `unit` already makes `U` invertible.
  have _ := hA
  have _ := hD
  set a := A.map (algebraMap ℚ ℂ)
  set d := D.map (algebraMap ℚ ℂ)
  set b := B.map (algebraMap ℚ ℂ)
  have hz := h z (by simp)
  have hz1 := h (z + 1) (by simp)
  have step : ∀ X : Matrix n n ℂ, (1 + (z + 1) • X) - (1 + z • X) = X := by
    intro X
    rw [add_smul, one_smul]
    abel
  have e1 : b * (a * U) = d * V :=
    calc b * (a * U) = b * ((1 + (z + 1) • a) * U) - b * ((1 + z • a) * U) := by
          rw [← mul_sub, ← sub_mul, step]
      _ = (1 + (z + 1) • d) * V - (1 + z • d) * V := by rw [hz1, hz]
      _ = d * V := by rw [← sub_mul, step]
  have e2 : b * U = V := by
    simp only [add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, e1] at hz
    exact add_right_cancel hz
  have hU : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at unit
    exact (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_of_mul_isUnit_right unit)
  have e3 : b * a = d * b := hU.mul_right_cancel <|
    calc b * a * U = b * (a * U) := mul_assoc _ _ _
      _ = d * V := e1
      _ = d * (b * U) := by rw [e2]
      _ = d * b * U := (mul_assoc _ _ _).symm
  refine ⟨Matrix.map_injective (algebraMap ℚ ℂ).injective ?_, e2⟩
  simpa only [Matrix.map_mul] using e3

end SectionConjecture.LogBound.PlaneAnchor
