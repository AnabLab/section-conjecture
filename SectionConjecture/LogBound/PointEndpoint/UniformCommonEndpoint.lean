import SectionConjecture.LogBound.PointEndpoint.EndpointArchRead

/-!
# Uniform comparison at the common endpoint

The centre values and the depth needed by the inverse chart are
controlled before the choice of embedding and root orders.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts Filter
open scoped Classical

variable {k R I Z T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] [Finite T] {q : R →+* qbar} {η : I → Option Z}

theorem eventual_physical_common (l : Receiver.Lift k q η) (entry : T → R)
    (D : Receiver.Control l.map entry) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ h : ℝ in atTop, ∀ (τ : qbar →+* ℂ) {J K : Type} [Fintype J] [Field K]
      {d : Axes J} {E : IntermediateField ℚ qbar} {φ : K →+* qbar} {N : ℕ}
      {e : J → ℕ+} {δ : Z → J} {hd : ∀ j, δ j ∈ d.free}
      (A : PointEndpoint.Chart T φ (Axes.common E e δ hd).subst N),
      (∀ x, A.f x = l.series (entry x)) →
      ∀ (W : J → ℝ) (θ : J → Circle) (σ κ : ℂ), (∀ j, (C + 3) * h ≤ W (δ j)) →
      ∀ x, ‖eval τ (holdSample d σ κ (tint e W θ)) (l.read (Axes.common E e δ hd) (entry x)) -
        τ (q (entry x))‖ ≤ Real.exp (-(C * h)) := by
  obtain ⟨B, hB, bound⟩ := liftSlope_uniform l entry D
  filter_upwards [eventually_ge_atTop (B + 1)] with h hh
  intro τ J K _ _ d E φ N e δ hd A hf W θ σ κ depth x
  have hpos : 0 < h := by linarith only [hB, hh]
  exact common_read_le (C := C * h) (M := B + 1) l entry D τ A hf
    (fun j => (bound τ N j).1) W θ σ κ (by positivity)
    (fun j => le_trans (by linarith only [hh, hpos] : C * h + (B + 1) + B ≤ (C + 3) * h)
      (depth j)) x ((bound τ N x).2.trans (Real.exp_le_exp.mpr (by linarith)))

end SectionConjecture.LogBound.PointEndpoint.Chart
