import SectionConjecture.LogBound.SeedEstimates.OutputCase

/-!
# Specialization in the marked coordinates

A constant change of basis commutes with specialization of a Laurent
flag. The inverse change gives the reverse inclusion, even when the
coordinate sets have different names.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation
open scoped LaurentSeries

/-- Specialize the Laurent flag before or after the same change of coordinates. -/
theorem sp_change {K I J : Type} [Field K] [Fintype I] (T : Matrix J I K)
    (hT : Function.Bijective T.mulVecLin) (F : ModuleFlag K⸨X⸩ I) :
    (ModuleFlag.map (castL T) F).sp = push T F.sp := by
  classical
  let : Module.Finite K (J → K) := Module.Finite.of_surjective T.mulVecLin hT.2
  let : Finite J := (Pi.linearIndependent_single_one J K).finite
  let : Fintype J := Fintype.ofFinite J
  let e := LinearEquiv.ofBijective T.mulVecLin hT
  let S := LinearMap.toMatrix' e.symm.toLinearMap
  have hST : S * T = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_one, toLin'_toMatrix']
    exact LinearMap.ext fun x => e.symm_apply_apply x
  have hTS : T * S = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul, toLin'_one, toLin'_toMatrix']
    exact LinearMap.ext fun x => e.apply_symm_apply x
  have back : Maps (ModuleFlag.map (castL T) F) F (castL S) := by
    rintro p _ ⟨x, hx, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, castL, castL, ← Matrix.map_mul, hST,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    exact hx
  have forward : Maps F (ModuleFlag.map (castL T) F) (castL T) :=
    fun _ x hx => ⟨x, hx, rfl⟩
  ext p x
  constructor
  · intro hx
    refine ⟨S *ᵥ x, CircleSeed.sp_maps back hx, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hTS, one_mulVec]
  · rintro ⟨y, hy, rfl⟩
    exact CircleSeed.sp_maps forward hy

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
