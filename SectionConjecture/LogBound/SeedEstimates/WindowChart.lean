import SectionConjecture.LogBound.SeedEstimates.LandingReference
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# The measured chart over the reference comparison

Both estimates need the same ordered basis, moves, formal transports
and effective gauge. Enlarging the region can change the analytic
exponent without changing the pairing length.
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

/-- A chart in an estimate that retains the full reference comparison. -/
structure WindowChart (r : PairLift u measured X H j W V) (p : S.Pick) (A : Type v) where
  family : EstimateFamily i
  lift : PairLift u measured family H j W V
  chart : LandingChart lift p A
  first : lift.first = r.first
  second : lift.second = r.second
  snap : family.snap S lift.pick = X.snap S r.pick
  duo : family.duo S lift.pick = X.duo S r.pick
  small : ☆(family.V.pairing.L ≤ ⬡((r.cost : ★ℕ)))

namespace WindowChart

variable {p : S.Pick} {A : Type v} {r : PairLift u measured X H j W V}
    (t : WindowChart r p A)

abbrev data := t.chart.data
abbrev grading := t.chart.grading
abbrev step := t.chart.step
abbrev a := t.chart.a
abbrev b := t.chart.b

def single (l : A) : WindowChart r p Unit :=
  ⟨t.family, t.lift, t.chart.single l, t.first, t.second, t.snap, t.duo, t.small⟩

theorem reference (u₀ : PairChart r pk L) :
    t.data.ν = diagonalNode (LeafData.pair r u₀).ν t.grading := by
  simp only [data, LandingChart.data, t.first, t.second, t.snap, t.duo]
  rfl

end WindowChart
end Data
end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
