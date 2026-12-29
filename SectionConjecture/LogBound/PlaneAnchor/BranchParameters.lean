import SectionConjecture.LogBound.PlaneAnchor.BranchDisks
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence.Analytic

/-- Parametrize a normalized branch before choosing its node axis.
An invertible scalar germ then gives the prescribed coordinate on Cn 1. -/
theorem branch_parameters {D : Type} [TopologicalSpace D] [Plots D]
    (x : D) (hd : HasDim x 1) :
    ∃ γ : ℂ → D, γ 0 = x ∧ HolIsoAt γ 0 ∧
      ∀ u : ℂ → ℂ, u 0 = 0 → AnalyticAt ℂ u 0 → deriv u 0 ≠ 0 →
        HolIsoAt (fun z : Cn 1 => γ (u (z 0))) 0 := by
  obtain ⟨e, hx⟩ := hd
  let L : ℂ ≃L[ℂ] Cn 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  let T : ℂ → Cn 1 := fun t => e x + L t
  let P : Cn 1 → ℂ := fun z => z 0
  have hL : HolIsoAt T 0 := by
    refine .of_fderiv_bijective (holAt_of_analyticAt
      (analyticAt_const.add ((L : ℂ →L[ℂ] Cn 1).analyticAt 0))) ?_
    rw [show T = fun t => e x + L t from rfl, fderiv_const_add, L.fderiv]
    exact L.bijective
  have he : HolIsoAt e.symm (T 0) := by
    simp only [T, map_zero, add_zero]
    exact RegChart.holIsoAt e.symm (e.map_source hx)
  have hγ : HolIsoAt (e.symm ∘ T) 0 := he.comp hL
  refine ⟨e.symm ∘ T, by simp [T, e.left_inv hx], hγ, ?_⟩
  intro u u0 ua ud
  have hu : HolIsoAt u 0 := by
    refine .of_fderiv_bijective (holAt_of_analyticAt ua) ?_
    rw [ua.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
    refine ⟨fun a b h => ?_, fun b => ⟨b / deriv u 0, ?_⟩⟩
    · simpa [ud] using h
    · simp [div_mul_cancel₀ _ ud]
  have hp : HolIsoAt P 0 :=
    .of_fderiv_bijective (holAt_of_analyticAt ((L.symm : Cn 1 →L[ℂ] ℂ).analyticAt 0))
      (by rw [show P = L.symm from rfl, L.symm.fderiv]; exact L.symm.bijective)
  have hγ' : HolIsoAt (e.symm ∘ T) ((u ∘ P) 0) := by
    simpa [P, u0] using hγ
  exact hγ'.comp ((show HolIsoAt u (P 0) from hu).comp hp)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
