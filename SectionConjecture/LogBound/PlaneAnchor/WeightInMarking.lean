import SectionConjecture.LogBound.PlaneAnchor.LimitColumns

/-!
# Transport of the weight filtration to a fixed marking

This file proves that a rational change of marking transports every step of the weight
filtration to the filtration of the conjugate logarithm, as in C2.13 of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix

/-- A fixed logarithm in the continued Betti marking gives a constant
weight filtration, even if the local marked expansions vary. -/
theorem weight_in_marking {n : Type} [Fintype n] [DecidableEq n]
    (A D : Matrix n n ℚ) (g : GL n ℚ) (hd : g.val * A * g.inv = D) (i : ℤ) :
    (weight (A.map (algebraMap ℚ ℂ)).mulVecLin i).map
      (g.val.map (algebraMap ℚ ℂ)).mulVecLin =
      weight (D.map (algebraMap ℚ ℂ)).mulVecLin i := by
  have hg : IsUnit (g.val.map (algebraMap ℚ ℂ)) :=
    g.isUnit.map (algebraMap ℚ ℂ).mapMatrix
  let G := (g.val.map (algebraMap ℚ ℂ)).mulVecLin
  have hinj : Function.Injective G := mulVec_injective_iff_isUnit.mpr hg
  have hsurj : Function.Surjective G := mulVec_surjective_iff_isUnit.mpr hg
  have hDG : D * g.val = g.val * A := by
    rw [← hd, Matrix.mul_assoc, Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
  have hcomp : (D.map (algebraMap ℚ ℂ)).mulVecLin.comp G =
      G.comp (A.map (algebraMap ℚ ℂ)).mulVecLin := by
    dsimp only [G]
    rw [← mulVecLin_mul, ← mulVecLin_mul, ← Matrix.map_mul, ← Matrix.map_mul, hDG]
  change (weight (A.map (algebraMap ℚ ℂ)).mulVecLin i).map G = _
  unfold weight
  split_ifs with hneg hzero hone
  · exact Submodule.map_bot G
  · rw [← LinearMap.range_comp, ← hcomp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  · rw [← LinearMap.ker_comp_of_ker_eq_bot (A.map (algebraMap ℚ ℂ)).mulVecLin
        (LinearMap.ker_eq_bot.mpr hinj),
      ← hcomp, LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective hsurj]
  · rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
