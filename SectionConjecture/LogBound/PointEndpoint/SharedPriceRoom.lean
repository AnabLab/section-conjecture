import SectionConjecture.LogBound.PointEndpoint.EndpointRoom
import SectionConjecture.LogBound.PointEndpoint.EndpointArchPrice
import SectionConjecture.LogBound.TorusLevels.BeltIssue

/-!
# One archimedean price on the time and error slots

The time price includes the cost of summing the truncated series.
An ordinary unit with constant term one costs at most the same price
as any of the endpoint lifts with the given uniform bound.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts PriceChange.RoleSlots Filter

/-- A common upper bound for the displacement and the ordinary unit loss. -/
def observedCost (Z : Type) [Fintype Z] (M : ℝ) : ℝ :=
  M + 1 + (geo (fun _ : Z => 1) (fun _ => 1) + (10 + M))

theorem liftSlope_le_observedCost {k R I Z T : Type} [CommRing k] [CommRing R]
    [Algebra (MvPolynomial I k) R] [Fintype Z] {q : R →+* qbar} {η : I → Option Z}
    (f : Lift k q η) (entry : T → R) (D : Control f.map entry) (ι : qbar →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (slope : D.slope (Emb.ofCompleted none ι) ≤ M)
    (inv : ∀ j, ‖(ι (q (entry j)))⁻¹‖ ≤ Real.exp M) (N : ℕ) (i : T) :
    liftSlope f entry D ι N i ≤ observedCost Z M := by
  let v := Emb.ofCompleted none ι
  let a₀ := q (entry i)
  have norm : ‖v.cHom a₀⁻¹‖ ≤ Real.exp M := by
    unfold v
    rw [Emb.cHom_ofCompleted, map_inv₀]
    exact inv i
  have hlog : Real.log ‖v.cHom a₀⁻¹‖ ≤ M := by
    by_cases hz : ‖v.cHom a₀⁻¹‖ = 0
    · rw [hz, Real.log_zero]
      exact hM
    exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr norm
  have disc : discount v N a₀ ≤ 10 + M := by
    change max 0 (10 * 1 + Real.log ‖v.cHom a₀⁻¹‖) ≤ _
    exact max_le (by positivity) (by linarith only [hlog])
  change D.slope v + 1 + (geo (fun _ : Z => 1) (fun _ => 1) + discount v N a₀) ≤ _
  exact add_le_add (add_le_add slope le_rfl) (add_le_add le_rfl disc)

theorem eventually_shared_room (Z : Type) [Fintype Z] (B : Scales.Band)
    {M charge : ℝ} (hM : 0 ≤ M) (hc : 0 < charge) (rate : ℝ) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, B.admits a s →
    ∀ {Δ : Type} {o n r : ℕ} (q : BeltAxes Δ o n r a charge),
      3 ≤ q.dep.delta.val → 3 ≤ q.dep.error.val →
    let S := rate + (observedCost Z M + Real.log ((⌊κ ^ 2⌋₊ : ℝ) + 2))
    let depth := q.dep.arc (Δ := Δ) κ s
    10 ≤ observedCost Z M ∧ S < depth time ∧
      (∀ i, S < depth (err i)) ∧ ∀ i, S < depth (shared (perturb i)) := by
  have low : 0 < B.lower := by
    have := B.gamma.1
    unfold Scales.Band.lower Scales.Band.upper
    positivity
  have big : 10 ≤ observedCost Z M := by
    have hg := geo_nonneg (fun _ : Z => 1) (fun _ => one_pos)
    unfold observedCost
    linarith only [hg, hM]
  have pos : 0 ≤ observedCost Z M := by linarith only [big]
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    endpoint_room low hc (C := 0) le_rfl pos rate 0] with κ hk fit
  intro a s adm Δ o n r q hδ herr S depth
  obtain ⟨_, ht, h, gap, _⟩ := fit a adm.1.1
  have room : S < 3 * κ := by
    change (0 + 1) * κ + observedCost Z M + S ≤ (0 + 3) * κ at gap
    linarith only [h, gap]
  refine ⟨big, ?_, fun _ => room.trans_le (mul_le_mul_of_nonneg_right herr hk),
    fun _ => room.trans_le (mul_le_mul_of_nonneg_right hδ hk)⟩
  change S < q.dep.time.val * κ ^ q.dep.a
  rw [q.time, q.exponent]
  exact ht

end SectionConjecture.LogBound.PointEndpoint.Chart
