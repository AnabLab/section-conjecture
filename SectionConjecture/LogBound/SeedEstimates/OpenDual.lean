import SectionConjecture.LogBound.SeedEstimates.WindowFrame
import SectionConjecture.LogBound.SeedEstimates.DualSeries
import SectionConjecture.LogBound.SeedEstimates.NodeInto

/-!
# Duality for a frame over a principal open

In the moving system (M3), dualizing before or after the choice of a compact
window gives the same frame. The original order of coordinates is retained.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open SeedCategory Pivot
open scoped LaurentSeries PowerSeries

variable {R S I P A : Type} [CommRing R] [CommRing S]
    [Fintype I] [DecidableEq I] [TopologicalSpace P]
    {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I}

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration (dualF dual_framed)

omit [TopologicalSpace P] in
/-- The inverse transpose and opposite grading realize the dual on
the same punctured disk and in the same ordering. -/
theorem BasisData.Realizes.dual {b : BasisData S I} {W : Set P} {ψ : P → S →+* ℂ}
    {H : P → ℂ → ModuleFlag ℂ I} (h : b.Realizes W ψ H) :
    BasisData.Realizes (S := S) (I := I) ⟨b.m, b.order, -b.deg, glDual b.series⟩ W ψ
      (fun p z => dualF (H p z)) := by
  obtain ⟨U, r, C, hr, hC, hb, ht, hg⟩ := h
  refine ⟨fun p z => ((U p z)⁻¹)ᵀ, r, max C (b.m * (b.m * (C * C) * C)),
    hr, lt_max_of_lt_left hC, ?_, ?_, ?_⟩
  · have hd := dual_bounds hb
    have e : dualFam (fun p z => (U p z).submatrix b.order b.order) =
        fun p z => ((U p z)⁻¹)ᵀ.submatrix b.order b.order := by
      funext p z
      rw [dualFam, inv_submatrix_equiv, transpose_submatrix]
    rw [e] at hd
    exact hd
  · have hs : HasSeriesFrame W ψ (b.series.val.submatrix b.order b.order)
        (fun p z => (U p z).submatrix b.order b.order) :=
      fun p hp i j => ht p hp (b.order i) (b.order j)
    have hu : IsUnit (b.series.val.submatrix b.order b.order) :=
      (isUnit_submatrix_equiv _ _).mpr b.series.isUnit
    have hc : IsUnit ((b.series.val.submatrix b.order b.order).map
        PowerSeries.constantCoeff).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((isUnit_iff_isUnit_det _).mp hu).map PowerSeries.constantCoeff
    intro p hp i j
    obtain ⟨i, rfl⟩ := b.order.surjective i
    obtain ⟨j, rfl⟩ := b.order.surjective j
    have hd := hs.dual hc (fun _ hy => hb.analyticAt hy (by simpa using hr)) p hp i j
    simpa only [inv_submatrix_equiv, transpose_apply, submatrix_apply, glDual_val,
      GeneralLinearGroup.coe_inv] using hd
  · intro p hp z hz hz'
    have hu : IsUnit (U p z) := (isUnit_submatrix_equiv b.order b.order).mp
      (hb p hp z hz').2.1
    have hd := dual_framed hu.unit b.deg
    rw [glDual_val, GeneralLinearGroup.coe_inv] at hd
    change dualF (H p z) = framed ((U p z)⁻¹)ᵀ (-b.deg)
    rw [hg p hp z hz hz']
    exact hd

/-- Dualization uses the same principal open and the formal inverse
transpose before any of the compact windows are chosen. -/
theorem OnOpen.dual (h : OnOpen φ ok F G) :
    OnOpen φ ok (fun K _ σ => dualF (F K σ)) (fun a p z => dualF (G a p z)) := by
  obtain ⟨x, hx, b, hf, ha⟩ := h
  refine ⟨x, hx, ⟨b.m, b.order, -b.deg, glDual b.series⟩, ?_, ?_⟩
  · intro K _ σ
    let τ : (Localization.Away x)⟦X⟧ →+* K⸨X⸩ :=
      (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map σ)
    have hd := dual_framed (GeneralLinearGroup.map τ b.series) b.deg
    rw [← map_glDual] at hd
    change dualF (F K (σ.comp (algebraMap R (Localization.Away x)))) =
      framed (GeneralLinearGroup.map τ (glDual b.series)).val (-b.deg)
    rw [hf σ]
    exact hd
  · exact fun W hw hW ψ hp hc a hok => BasisData.Realizes.dual (ha W hw hW ψ hp hc a hok)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
