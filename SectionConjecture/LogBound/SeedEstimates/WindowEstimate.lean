import SectionConjecture.LogBound.SeedEstimates.MovingFrames
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.PeriodLowerBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# Doubt 3: the cusp estimate on a compact set of prescribed markings

Part of #2721 and of doubt 3 in #3672. `exists_ready_cover` (in `MovingFrames`) needs a compact
set `W` of markings inside the set `X.S` of a good estimate. OAI's estimate lives on
`region X j = j.lift '' Here`, and a displaced centre need not lie there. Here the estimate is
made on `W` itself, for the same variation family, as OAI does on the region in `archive`
(`GeometricDetection/UniformCost.lean`):

* `uniformPeriod_of_tests`: the `UniformPeriod` of the variation family of a detector family,
  assembled from the same pieces as in `archive`;
* `good_on_window`: on a window `W`, one growth term bounds the cusp estimate of every adapted
  gauge of height at most `q` (`UniformPeriod.cuspEstimate` with the window `W` in place of
  the region);
* `gauges_on_window`: the gauges of `UniformCost.gauges` give, at every point of `W`, a good
  regauged estimate on `W` with invertible frame at the point;
* `ready_on_window`: with `W` compact, one depth `u` on a finite gauge cover of `W`
  (`exists_ready_cover`), so `W ⊆ X.S` holds with `X.S = W`.

The window `Window W` of a compact `W` is #3691 (`window_of_compact`); it is a hypothesis here.

What changes against OAI's estimate on the region: only the set (`W` in place of the region)
and the two numbers `K` and `q`. The hall, the variation family, the boundary variation `c`,
the direction coordinates and the markings are the same. The choice is not circular: `q` is
taken first, from `UniformCost.gauges`, which depends only on the variation family; then `k`
from `UniformPeriod.cuspEstimate` on the window `W` with that `q`. One `k` serves the whole of
`W`; the gauge cover and the depth `u` of `ready_on_window` are per fixed width `m`, so users fix
the finitely many detector orders first. `windowEstimate` is a placeholder: consumers use the
regauged estimates, never the placeholder itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric FlagGeneration.GrowthBounds FlagGeneration.GeometricDetection
open scoped Matrix.Norms.Elementwise

noncomputable section

local instance : HodgeMetric.Rules := HodgeMetric.rules

variable [Tangent.Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type}
  [Fintype ι] {B : BoundaryPair E ι} {b : NearbyMark B} {G : VariationBase B}
  {n : ℕ → FI} {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}

variable (G c) in
/-- The estimate of the variation at width `m` on a set `W` of markings, with the bounds `K`
and `q`. Its own gauge is the identity; every use regauges it (`regauged`). -/
abbrev windowEstimate (m K q : ℕ) (W : Set B.D.Mark) : HodgeEstimate (n m) :=
  ⟨E, ι, B, G, b, V m, c m, 1, 0, K, q, W⟩

/-- The `UniformPeriod` of the variation family of a detector family, from the same pieces as
in OAI's `archive`. -/
theorem uniformPeriod_of_tests [DecidableEq ι] {S : Hall} {k : Type} [DecidableEq k]
    [Fintype k] [Nonempty k] {P : Panel 2 S k} {j : Pass S B.D} {u t : ι}
    (π : ∀ m, ((c m).panel.pull j).Map P) (hf : ∀ m, HodgeTest m G u t (π m))
    (econ : UniformCost (n := n) V) {pb : GrowthTerm}
    (ph : ∀ m, WithinBound ⟨m, .two⟩ ((π m).β, (π m).dR) pb) : UniformPeriod G c :=
  ⟨fun m => (hf m).good, fun m => (hf m).gen, econ.shift, econ.prices, econ.upper,
    audit π (fun m => (hf m).epi) econ.prices ph⟩

/-- On a window `W`, one growth term bounds the cusp estimate of the variation at every width,
for every adapted gauge of height at most `q`. -/
theorem good_on_window (h : UniformPeriod G c) {W : Set B.D.Mark} (hW : Window W)
    (q : GrowthTerm) :
    ∃ k : GrowthTerm, ∀ m (g : Matrix (n m) (n m) B.A) (e : n m → ℤ),
      (V m).Adapts g e → HeightBound.withinBound .two (q.eval m) g →
      (regauged (windowEstimate G c m (k.eval m) (q.eval m) W) g e).Good
        (max (k.eval m) (max (V m).w.natAbs (V m).pairing.L)) := by
  obtain ⟨k, hk⟩ := h.cuspEstimate hW q
  exact ⟨k, fun m g e ha hq => ⟨h.good m, hk m, ha, hq, le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩⟩

/-- At every point of a window `W`, a good regauged estimate on `W` whose frame is invertible
at the point: the gauges of `UniformCost.gauges`. This is the hypothesis `hg` of
`exists_ready_cover`. -/
theorem gauges_on_window (h : UniformPeriod G c) (econ : UniformCost (n := n) V)
    {W : Set B.D.Mark} (hW : Window W) :
    ∃ q k : GrowthTerm, ∀ m, ∀ y ∈ W, ∃ (g : Matrix (n m) (n m) B.A) (e : n m → ℤ),
      (regauged (windowEstimate G c m (k.eval m) (q.eval m) W) g e).Good
        (max (k.eval m) (max (V m).w.natAbs (V m).pairing.L)) ∧
      IsUnit ((regauged (windowEstimate G c m (k.eval m) (q.eval m) W) g e).frame y) := by
  obtain ⟨q, hq⟩ := econ.gauges
  obtain ⟨k, hk⟩ := good_on_window h hW q
  refine ⟨q, k, fun m y _ => ?_⟩
  obtain ⟨g, e, ha, hu, hp⟩ := hq m (B.base.pt (B.D.loc y))
  exact ⟨g, e, hk m g e ha hp.fst, hu⟩

/-- One depth on a compact window: finitely many adapted gauges, compact pieces covering `W`
on which their frames are invertible, and one `u`, for the estimate on `W` itself. -/
theorem ready_on_window (h : UniformPeriod G c) (econ : UniformCost (n := n) V)
    {W : Set B.D.Mark} (hc : IsCompact W) (hW : Window W) (Λ : Set (ι → ℂ))
    (hΛ : Bornology.IsBounded Λ) :
    ∃ q k : GrowthTerm, ∀ m, ∃ (N : ℕ) (g : Fin N → Matrix (n m) (n m) B.A)
      (e : Fin N → n m → ℤ) (U : Fin N → Set B.D.Mark) (u : ℝ),
      (∀ i, (regauged (windowEstimate G c m (k.eval m) (q.eval m) W) (g i) (e i)).Good
        (max (k.eval m) (max (V m).w.natAbs (V m).pairing.L))) ∧
      (∀ i, IsCompact (U i)) ∧ (∀ i, U i ⊆ W) ∧ W ⊆ ⋃ i, U i ∧ 1 ≤ u ∧
      (∀ a ∈ Λ, ‖a‖ ≤ Real.exp u) ∧
      ∀ i, ∀ y ∈ U i,
        (regauged (windowEstimate G c m (k.eval m) (q.eval m) W) (g i) (e i)).Ready y u ∧
        both ((c m).P y) ≤ Real.exp u ∧
        ‖(regauged (windowEstimate G c m (k.eval m) (q.eval m) W) (g i) (e i)).frame y‖ ≤
          Real.exp u := by
  obtain ⟨q, k, hg⟩ := gauges_on_window h econ hW
  exact ⟨q, k, fun m => exists_ready_cover (windowEstimate G c m (k.eval m) (q.eval m) W) W hc
    subset_rfl (hg m) Λ hΛ⟩

end

end SectionConjecture.LogBound.SeedEstimates
