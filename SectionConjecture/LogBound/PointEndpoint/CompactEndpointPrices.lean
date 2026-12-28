import SectionConjecture.LogBound.LocalSplitting.CompactControl
import SectionConjecture.LogBound.TorusExpansion.BeltCommonReadings

/-!
# Common endpoint prices over a compact family

Trmark 119–141 and trperiod 982–1013. Apply the uniform Taylor estimate
to the endpoint coordinates themselves. Only their positive degrees
enter the displacement price, so the lift and its embedding may vary
over the whole compact family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts PriceChange.RoleSlots Filter
open scoped Classical

variable {k R I Z T U : Type} [Field k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Algebra.Etale (MvPolynomial I k) R] [Fintype I] [Fintype Z] [Finite T]
    [TopologicalSpace U] (x : U → R →+* ℂ) {P : Set U} (hP : IsCompact P)
    (hx : ∀ a, ContinuousOn (fun t => x t a) P) (η : I → Option Z) (entry : T → R)

include hP hx in
set_option maxHeartbeats 400000 in
/-- The threshold precedes the choice of common centre, embedding, lift,
mesh and root orders. Use a reciprocal bound at the observed centre and
reserve twice the current scale on each free perturbation slot. -/
theorem eventually_compact_common_prices :
    ∀ᶠ κ : ℝ in atTop, ∀ (q : R →+* qbar) (f : Receiver.Lift k q η) (ι : qbar →+* ℂ),
      (∃ t ∈ P, ι.comp q = x t) → (∀ j, ‖(ι (q (entry j)))⁻¹‖ ≤ Real.exp κ) →
    ∀ {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
      (s : ℝ) (j₀ : Z ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      2 < belt.dep.delta.val → ∀ E₀ : IntermediateField ℚ qbar,
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart T φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∃ g : Common Δ → ℝ, chart.Prices (Emb.ofCompleted none ι) e g ∧
      (∀ j, ‖z j‖ < rad e g j) ∧ ∀ i, g (perturb (j₀ i)) ≤ 2 * κ := by
  obtain ⟨M, _, ready⟩ := Receiver.compact_control (k := k) x hP hx η entry
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (M + 11 + geo (fun _ : Z => 1) (fun _ => 1))] with κ hk slope
  intro q f ι ht inv a charge Δ _ o n r belt s j₀ ξ σ₀ κ₀ hδ E₀
  obtain ⟨D, le⟩ := ready q f ι ht
  exact belt_common_prices f entry D ι hk
    (by linarith only [slope, le]) inv belt s j₀ ξ σ₀ κ₀ hδ E₀

end SectionConjecture.LogBound.PointEndpoint.Chart
