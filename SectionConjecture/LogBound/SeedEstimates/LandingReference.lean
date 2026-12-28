import SectionConjecture.LogBound.SeedEstimates.LandingChart
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# Relation to the original comparison family

The active Laurent flag, effective gauge and spin are unchanged.
The Betti grading and the initial turn are taken at the landing.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

universe z v w

variable {R P : Type} [CommRing R] [Tangent.Current]
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

section Data

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
  {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
  {X : EstimateFamily i}
  {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type w} {pk : Ctr → S.Pick} {measured : Set S.Pick}

namespace LandingChart

variable {p : S.Pick} {A : Type v} {r : PairLift u measured X H j W V}
    (t : LandingChart r p A)

/-- Evaluate at a single label after choosing the comparison world. -/
def single (l : A) : LandingChart r p Unit where
  y := t.y
  step _ := t.step l
  landing _ := t.landing l
  diagonal _ := t.diagonal l
  depth := t.depth
  limited := t.limited
  a _ := t.a l
  b _ := t.b l
  ready _ := t.ready l
  first_size _ := t.first_size l
  second_size _ := t.second_size l
  first_hit _ := t.first_hit l
  second_hit _ := t.second_hit l
  first := t.first
  second := t.second
  first_pin _ := t.first_pin l
  second_pin _ := t.second_pin l
  paid := t.paid

theorem reference (u₀ : PairChart r pk L) :
    t.data.ν = diagonalNode (LeafData.pair r u₀).ν t.grading := rfl

end LandingChart
end Data
end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
