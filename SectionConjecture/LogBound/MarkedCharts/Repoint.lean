import SectionConjecture.LogBound.MarkedCharts.ChartEnd
import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# The common chart point of the two issued lifts

Reindex the centre by equality of base evaluations. Substitution
on every function also identifies the final points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings
open Arith VolumeComparison Puiseux LocalSplitting Specialize

section Repoint
variable {R I K J : Type} [CommRing R] [Field K] [Fintype J] {u : I → Rˣ}
  {a a' : R →+* K} {p : Option Nat.Primes} {σ : K →+* completedAt p}

/-- Change the name of the central evaluation. The two arguments, the
convergent sections, and hence the type of `Above` remain unchanged. -/
def ChartEnd.atLift (c : ChartEnd u a σ J) (e : a = a') : ChartEnd u a' σ J where
  e := c.e
  h := c.h
  z := c.z
  w := c.w
  first := c.first
  last := c.last
  ρ := c.ρ
  centre r := (c.centre r).trans (congrArg σ (RingHom.congr_fun e r))
  g := c.g
  based := c.based
  bill := c.bill
  series i := by
    rw [← e]
    exact c.series i

/-- Reindexing at the nominated central point does not change the path. -/
theorem ChartEnd.atLift_project (c : ChartEnd u a σ J) (e : a = a')
    (τ : completedAt p →+* ℂ) (p₀ : c.Above τ) :
    HEq ((c.atLift e).project τ p₀) (c.project τ p₀) := by
  subst a'
  rfl

/-- The full base equality allows both tuples to be read in a single
reference chart. Matching just the unit coordinates gives less. -/
theorem ChartEnd.same_point {L : Type} [Fintype L]
    (c : ChartEnd u a σ J) (c' : ChartEnd u a' σ (L ⊕ J))
    (τ : completedAt p →+* ℂ) (t : L → completedAt p)
    (hw : c'.w = Sum.elim t c.w)
    (hs : ∀ r, spec σ t (c'.ρ r).val = up σ (c.ρ r).val) :
    c.point τ = c'.point τ := by
  symm
  refine RingHom.ext fun r => ?_
  have ha : Absolute σ c'.w (c'.ρ r).val := (c'.ρ r).property.2
  change τ (eval σ c'.w (c'.ρ r).val) = τ (eval σ c.w (c.ρ r).val)
  have ha' := Eq.mp (congrArg (fun z => Absolute σ z (c'.ρ r).val) hw) ha
  exact congrArg τ ((congrArg (fun z => eval σ z (c'.ρ r).val) hw).trans
    (eval_eq_of_spec σ t (hs r) ha'))

end Repoint

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
