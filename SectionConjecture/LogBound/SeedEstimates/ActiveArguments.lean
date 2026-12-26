import SectionConjecture.LogBound.SeedEstimates.ArchSlice

/-!
# Variation of the two active arguments

The coordinates supplied to the chart are already roots. On the
original torus the resulting full argument agrees with the palette.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

theorem continuous_roots (ℓ : PrescribedBranch ℂ) : Continuous (Puiseux.tint ℓ.e ℓ.S) := by
  unfold Puiseux.tint
  fun_prop

/-- Phase tolerance for any prescribed displacement of the root arguments. -/
theorem phase_tolerance (ℓ : PrescribedBranch ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ θ φ : Spin, dist θ φ ≤ δ →
      dist (Puiseux.tint ℓ.e ℓ.S θ) (Puiseux.tint ℓ.e ℓ.S φ) ≤ ε := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_roots ℓ)) ε he
  exact ⟨δ / 2, half_pos hd, fun _ _ e => (h (e.trans_lt (half_lt_self hd))).le⟩

namespace Wire

variable (p : Wire L ℓ σ)

/-- Leave every passive argument at its original value. -/
def extend (x : Bool → ℂ) : p.A → ℂ :=
  Function.update (Function.update (p.palette 1) (p.axis true) (x true)) (p.axis false) (x false)

theorem extend_tint (θ : Spin) : p.extend (Puiseux.tint ℓ.e ℓ.S θ) = p.palette θ := by
  funext j
  by_cases h : j = p.axis false
  · rw [h, extend, Function.update_self, p.active]
  by_cases t : j = p.axis true
  · rw [extend, Function.update_of_ne h, t, Function.update_self, p.active]
  simp only [extend, palette, Puiseux.tint, Function.update_of_ne h, Function.update_of_ne t]

theorem extend_continuous : Continuous p.extend := by
  apply continuous_pi
  intro j
  by_cases h : j = p.axis false
  · simp only [h, extend, Function.update_self]
    exact continuous_apply _
  by_cases t : j = p.axis true
  · simp only [extend, Function.update_of_ne h]
    simp only [t, Function.update_self]
    exact continuous_apply _
  simp only [extend, Function.update_of_ne h, Function.update_of_ne t]
  exact continuous_const

/-- Analyticity on an arbitrary complex arc. -/
theorem extend_analytic {γ : ℂ → Bool → ℂ} {z : ℂ} (hγ : AnalyticAt ℂ γ z) :
    AnalyticAt ℂ (p.extend ∘ γ) z := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  by_cases h : j = p.axis false
  · simp only [Function.comp_apply, h, extend, Function.update_self]
    exact analyticAt_pi_iff.mp hγ false
  by_cases t : j = p.axis true
  · simp only [Function.comp_apply, extend, Function.update_of_ne h]
    simp only [t, Function.update_self]
    exact analyticAt_pi_iff.mp hγ true
  simp only [Function.comp_apply, extend, Function.update_of_ne h, Function.update_of_ne t]
  exact analyticAt_const

end Wire
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
