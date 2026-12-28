import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Separation.Lemmas

/-!
# The rational residue is constant in a continuous marking

This file proves step C2.13 of the plan on issue #2721. Let `g x` be rational changes of marking
and `U x` complex frames such that the comparison matrix `P x = (g x) (U x)` is continuous in `x`,
and let the rational residue `A x` correspond to the continuous residue `c • R x` through `U x`.
Then `(g x) (A x) (g x)⁻¹` does not depend on `x`, if the base is connected.

Indeed, after extension of scalars to `ℂ` this matrix is `c • (P x) (R x) (P x)⁻¹`, which is
continuous in `x`, while its entries lie in the countable set `ℚ ⊆ ℂ`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Matrix

namespace FaceResidue

/-- A continuous complex function with rational values on a connected space is constant. -/
theorem eq_of_continuous_ratCast {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℚ} (hf : Continuous fun x => algebraMap ℚ ℂ (f x)) (x y : X) : f x = f y := by
  apply (algebraMap ℚ ℂ).injective
  exact (Set.countable_range (algebraMap ℚ ℂ)).isTotallyDisconnected _
    (Set.range_subset_iff.2 fun z => Set.mem_range_self (f z)) (isPreconnected_range hf)
    (Set.mem_range_self x) (Set.mem_range_self y)

/-- The inverse of a continuous family of invertible complex matrices is continuous. -/
theorem continuous_inv {X : Type} [TopologicalSpace X] {n : Type} [Fintype n] [DecidableEq n]
    {P : X → Matrix n n ℂ} (hP : Continuous P) (hu : ∀ x, IsUnit (P x)) :
    Continuous fun x => (P x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hP.matrix_det.inv₀ fun x => ((Matrix.isUnit_iff_isUnit_det _).1 (hu x)).ne_zero).smul
    hP.matrix_adjugate

end FaceResidue

/-- A continuous comparison in the chosen marking and a continuous residue
in the de Rham frame force the rational residue to be constant in that
marking. Neither the local frames nor the marking changes need be continuous. -/
theorem constant_face_residue {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    {n : Type} [Fintype n] [DecidableEq n]
    (g : X → GL n ℚ) (U : X → GL n ℂ)
    (A : X → Matrix n n ℚ) (R : X → Matrix n n ℂ) (c : ℂ)
    (period : Continuous (fun x => (g x).val.map (algebraMap ℚ ℂ) * (U x).val))
    (residue : Continuous R)
    (intertwine : ∀ x, (A x).map (algebraMap ℚ ℂ) * (U x).val =
      c • ((U x).val * R x)) :
    ∃ D : Matrix n n ℚ, ∀ x, (g x).val * A x * (g x).inv = D := by
  set P : X → Matrix n n ℂ := fun x => (g x).val.map (algebraMap ℚ ℂ) * (U x).val with hPdef
  have hu : ∀ x, IsUnit (P x) := fun x =>
    ((g x).isUnit.map (algebraMap ℚ ℂ).mapMatrix).mul (U x).isUnit
  -- The scalar extension of `g A g⁻¹` is `c • P R P⁻¹`.
  have key : ∀ x, ((g x).val * A x * (g x).inv).map (algebraMap ℚ ℂ) =
      c • (P x * R x * (P x)⁻¹) := by
    intro x
    have hdet : IsUnit (P x).det := (Matrix.isUnit_iff_isUnit_det _).1 (hu x)
    have hg : (g x).inv.map (algebraMap ℚ ℂ) * (g x).val.map (algebraMap ℚ ℂ) = 1 := by
      rw [← Matrix.map_mul, (g x).inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
    have hmul : ((g x).val * A x * (g x).inv).map (algebraMap ℚ ℂ) * P x = c • (P x * R x) := by
      calc ((g x).val * A x * (g x).inv).map (algebraMap ℚ ℂ) * P x
          = (g x).val.map (algebraMap ℚ ℂ) * (A x).map (algebraMap ℚ ℂ) *
              ((g x).inv.map (algebraMap ℚ ℂ) * (g x).val.map (algebraMap ℚ ℂ)) * (U x).val := by
            simp only [hPdef, Matrix.map_mul, Matrix.mul_assoc]
        _ = c • (P x * R x) := by
            rw [hg, Matrix.mul_one, Matrix.mul_assoc, intertwine x, Matrix.mul_smul,
              ← Matrix.mul_assoc]
    rw [← Matrix.smul_mul, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  have hcont : Continuous fun x => ((g x).val * A x * (g x).inv).map (algebraMap ℚ ℂ) := by
    simp only [key]
    exact ((period.matrix_mul residue).matrix_mul
      (FaceResidue.continuous_inv period hu)).const_smul c
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨(g x₀).val * A x₀ * (g x₀).inv, fun x => ?_⟩
  ext i j
  exact FaceResidue.eq_of_continuous_ratCast
    (f := fun x => ((g x).val * A x * (g x).inv) i j) (hcont.matrix_elem i j) x x₀

end SectionConjecture.LogBound.PlaneAnchor.Transport
