import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves

/-!
# A paired chart on one displaced fibre

The centre, its two flags and its Betti grading are fixed across
labels. Normalize the turn at the same pick to eliminate its
reference transport.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

universe z v

variable {R P : Type} [CommRing R] [Tangent.Current]
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

section Data

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
  {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
  {X : EstimateFamily i}
  {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v} {pk : Ctr → S.Pick} {measured : Set S.Pick}

/-- A single centre, with any family of its marked lifts. -/
structure LandingChart (r : PairLift u measured X H j W V) (p : S.Pick) (A : Type v) where
  y : X.Mark
  step : A → X.Step
  landing (l : A) : X.landing (step l) = y
  diagonal (l : A) : ☆((X.shot ⬡(step l)).tr = 1)
  depth : ★ℝ
  limited : Limited depth
  a : A → X.Slope
  b : A → X.Slope
  ready (l : A) : ☆(X.Ready (⬡(step l)).y ⬡depth)
  first_size (l : A) : ☆(‖⬡(a l)‖ ≤ Real.exp ⬡depth)
  second_size (l : A) : ☆(‖⬡(b l)‖ ≤ Real.exp ⬡depth)
  first_hit (l : A) : ☆(∃ a₀, (⬡(step l)).φ ∘ a₀ = ⬡(a l))
  second_hit (l : A) : ☆(∃ b₀, (⬡(step l)).φ ∘ b₀ = ⬡(b l))
  first : AnalyticFrame (Poly S.k) i.E
  second : AnalyticFrame (Poly S.k) i.E
  first_pin (l : A) (s) : InSmallDisc (Poly S.k) s →
    first.F s = X.flag (X.visit (X.landing (step l)) (a l) s)
  second_pin (l : A) (s) : InSmallDisc (Poly S.k) s →
    second.F s = X.flag (X.visit (X.landing (step l)) (b l) s)
  paid : p ∈ measured

namespace LandingChart

variable {p : S.Pick} {A : Type v} {r : PairLift u measured X H j W V}
    (t : LandingChart r p A)

def grading : GL (i.E × i.E) (★ℂ) :=
  glTens (X.fork t.y, glDual (X.fork t.y))

def data : LeafData S Unit (fun _ => A) where
  ν := {
    tag := ()
    J := i.E × i.E
    Y := let Y := (X.snap S r.pick).tensor (X.snap S r.pick).dual
         { Y with H := fun _ => t.grading, move := fun a n => Y.across a n a 0 }
    G := r.first.F.tensor (dualF r.second.F)
    E := X.duo S r.pick }
  weight p := let F := X.weight (X.landing (r.pick p))
              F.tensor (dualF F)
  flag _ s := (t.first.F s).tensor (dualF (t.second.F s))
  displacedWeight _ _ := let F := X.weight t.y
                         F.tensor (dualF F)
  displacedGauge _ _ := pairedGauge X S t.y
  note _ l _ h := Displaced.pairSeed
    ☆(X.note ⬡(t.step l) ⬡(t.a l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))
    ☆(X.note ⬡(t.step l) ⬡(t.b l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))

end LandingChart
end Data
end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
