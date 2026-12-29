import SectionConjecture.LogBound.SeedEstimates.PlanCharts
import SectionConjecture.LogBound.SeedEstimates.OrdinaryDual
import SectionConjecture.LogBound.SeedEstimates.OpenDual
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# Dual charts for the ordinary diagram

Trperiod 1145–1155 and Addendum (M3). The inverse transpose of a fixed
formal frame serves all windows, with the original numbering and opposite degrees.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport SeedCategory Pivot NodeFrame
open scoped PowerSeries LaurentSeries Kronecker

variable {R P : Type} [CommRing R] [Tangent.Current] {s : Input R P}

/-- The dual chart uses opposite degrees and the inverse transpose
of the horizontal curve, with the original coordinates. -/
theorem Input.Chart.dual_exists (a : s.Chart) :
    ∃ l : s.dual.Chart, (∀ i : s.n, l.deg i = -a.deg i) ∧
      ∀ (φ : P → R →+* ℂ) (W : Set P) (U : P → ℂ → Matrix s.n s.n ℂ),
        a.Bounds φ U W → l.Bounds φ (fun p z => ((U p z)⁻¹)ᵀ) W := by
  have hflag {K : Type} [Field K] (ψ : R →+* K) :
      s.dual.flag K ψ = framed (Pivot.spec ψ (glDual a.T).val) (-a.deg) := by
    let τ : R⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
    have h := dual_framed (GeneralLinearGroup.map τ a.T) a.deg
    rw [← map_glDual] at h
    change dualF (s.flag K ψ) = framed (GeneralLinearGroup.map τ (glDual a.T)).val (-a.deg)
    rw [a.flag ψ]
    exact h
  let l : s.dual.Chart := ⟨a.m, a.order, -a.deg, glDual a.T, hflag⟩
  refine ⟨l, fun _ ↦ rfl, ?_⟩
  intro φ W U h
  obtain ⟨ht, r, C, hr, hC, hb⟩ := h
  refine ⟨?_, r, max C ((a.m : ℝ) * ((a.m : ℝ) * (C * C) * C)),
    hr, lt_max_of_lt_left hC, ?_⟩
  · have hs : HasSeriesFrame W φ (a.T.val.submatrix a.order a.order)
        (fun p z ↦ (U p z).submatrix a.order a.order) :=
      fun p hp i j ↦ ht p hp (a.order i) (a.order j)
    have hu : IsUnit (a.T.val.submatrix a.order a.order) :=
      (isUnit_submatrix_equiv _ _).mpr a.T.isUnit
    have hc : IsUnit ((a.T.val.submatrix a.order a.order).map
        PowerSeries.constantCoeff).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((isUnit_iff_isUnit_det _).mp hu).map PowerSeries.constantCoeff
    intro p hp i j
    obtain ⟨i, rfl⟩ := a.order.surjective i
    obtain ⟨j, rfl⟩ := a.order.surjective j
    have hd := hs.dual hc (fun _ hy ↦ hb.analyticAt hy (by simpa using hr)) p hp i j
    change taylorSeries 0 (fun z => ((U p z)⁻¹)ᵀ (a.order i) (a.order j)) =
      PowerSeries.map (φ p) ((glDual a.T).val (a.order i) (a.order j))
    rw [glDual_val, GeneralLinearGroup.coe_inv]
    simpa only [inv_submatrix_equiv, transpose_apply, submatrix_apply] using hd
  · have hd := dual_bounds hb
    have e : dualFam (fun p z ↦ (U p z).submatrix a.order a.order) =
        fun p z ↦ ((U p z)⁻¹)ᵀ.submatrix a.order a.order := by
      funext p z
      rw [dualFam, inv_submatrix_equiv, transpose_submatrix]
    rw [e] at hd
    exact hd

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
