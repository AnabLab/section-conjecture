import SectionConjecture.LogBound.SeedEstimates.DisplacedBound
import SectionConjecture.LogBound.SeedEstimates.DisplacedCasts
import SectionConjecture.LogBound.SeedEstimates.LandingChart

/-!
# Costs of the centre grading

The landing is common to all labels. Readiness at any one of them
bounds both directions of the same grading, before choosing a turn.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open scoped LaurentSeries

universe v
variable [Tangent.Current] {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {L : Type v}

theorem LandingChart.costs :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : LandingChart r p L) (_l : L)
      {m : ℕ}, r.cost + r.cost ≤ m →
      Casts t.grading m ∧ Both (Poly S.k) t.grading := by
  eventually M =>
  intro _ _ _ S _ u i _ X p measured r t l m le
  refine ⟨(‡displaced_pair_casts r.cert t.y).1.mono le, ?_⟩
  have ready : ☆(X.Ready ⬡(t.y) ⬡(t.depth)) := by
    rw [← t.landing l]
    have rl := t.ready l
    transfer [rl]
    exact rl
  exact ‡displaced_pair_bound r.cert t.y t.limited ready

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
