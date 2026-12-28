import SectionConjecture.LogBound.SeedEstimates.ColdOrders

/-!
# The full landing on a prescribed desk open

The parameter of the open is retained through the cold step. It can be
multiplied by the chart and path tests before choosing a marked origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree
open FlagInterpolation (push)

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
    {s : LivePlan (admissible d B.selection) E}

/-- Fixed-open form of `landing_source` with the identity display. -/
def LivePlan.LandingAt (s : LivePlan (admissible d B.selection) E)
    (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π) (x : E.1.A) : Prop :=
  x ≠ 0 ∧ ∃ (l : s.plan.Charts) (r : s.plan.Orders)
      (n m : ℕ) (e : Fin m ≃ s.root.n.α) (k : Fin m → ℤ),
    ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ (u : s.plan.Curves) (ρ : ℝ), 0 < ρ ∧
        s.plan.covered l u {v | v.y ∈ W} ∧
        s.plan.estimates l r u {v | v.y ∈ W} ∧
        s.plan.periods {v | v.y ∈ W} ∧
        (∀ i (p : EmbeddingReturn E.1), p.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
          s.plan.fuelRead l u i p z =
            ⟨(s.plan.tree.input i).2.n, (Requests.at_code.{z,v} (B := B) s.plan s.allowed i).2.walk p z⟩) ∧
        ∃ w : (s.table π onto).Window s.plan, (∃ hm : w.m = m,
          w.order = (finCongr hm).trans e ∧ w.deg = k ∘ finCongr hm) ∧
          w.W = {v | v.y ∈ W} ∧ w.b = 1 ∧ w.N = n ∧ w.Specializes ∧ w.SourceGoal ∧
          ∀ p ∈ w.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < w.r →
            s.plan.read l u p z = push (MatrixApprox.basisMap ℂ w.order) (w.F p z)

theorem LivePlan.landing_at [HodgeMetric.Rules] (s : LivePlan (admissible d B.selection) E)
    (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π) :
    ∃ x : E.1.A, LivePlan.LandingAt.{z,v} (B := B) s π onto x := by
  obtain ⟨l, r, x, hx, land⟩ := LivePlan.landing_source.{z,v} (B := B) s π onto 1
  exact ⟨x, hx, l, r, land⟩

theorem LivePlan.LandingAt.shrink {x y : E.1.A}
    (h : LivePlan.LandingAt.{z,v} (B := B) s π onto x)
    (hy : y ≠ 0) (sub : ∀ t, E.1.eval t y ≠ 0 → E.1.eval t x ≠ 0) :
    LivePlan.LandingAt.{z,v} (B := B) s π onto y := by
  obtain ⟨_, l, r, n, m, e, k, land⟩ := h
  exact ⟨hy, l, r, n, m, e, k, fun W hw hc reg =>
    land W hw hc (fun t ht => sub t (reg t ht))⟩

set_option maxHeartbeats 400000 in
/-- Orders may change, but neither a new test nor a smaller disc is needed.
The code and the actual request at each occurrence are definitionally the same. -/
theorem ColdCoordinates.landing_at [HodgeMetric.Rules]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 E.1 I} {F : ModuleFlag K I}
    {p : CentralPlan (admissible d B.selection) E X F s}
    {C : Matrix s.root.n J ℚ} (cold : ColdCoordinates p C) {x : E.1.A}
    (h : LivePlan.LandingAt.{z,v} (B := B) s π onto x) :
    LivePlan.LandingAt.{z,v} (B := B) cold.live π onto x := by
  obtain ⟨hx, l, r, n, m, e, k, land⟩ := h
  obtain ⟨r', extend⟩ := cold.extend_orders r
  refine ⟨hx, l, r', n, m, e.trans cold.numbering, k, ?_⟩
  intro W hw hc reg
  obtain ⟨u, ρ, hρ, cov, est, _, fuel, w, ⟨hm, he₀, hk₀⟩, hw, _, hn, spec, _, read⟩ :=
    land W hw hc reg
  have per := (cold.live.plan.landing_periods W hc
    (Requests.period_bounds (B := B) cold.live.plan cold.live.allowed W hc)).1
  obtain ⟨w', ⟨he, ho, hk⟩, hset, hb, hN, spec', src, hr, eq⟩ :=
    cold.window_read (π := π) (onto := onto) w spec
  refine ⟨u, ρ, hρ, cov, extend l u _ est, per, fuel, w', ?_, hset.trans hw, hb,
    hN.trans hn, spec', src, ?_⟩
  · subst m
    refine ⟨he, ?_, ?_⟩
    · rw [ho, he₀] <;> rfl
    · rw [hk, hk₀] <;> rfl
  · intro y hy z hz hzr
    rw [hr] at hzr
    rw [hset] at hy
    rw [cold.read, read y hy z hz hzr, eq y hy z hz hzr]
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
