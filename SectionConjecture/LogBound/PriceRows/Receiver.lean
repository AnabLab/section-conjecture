import SectionConjecture.LogBound.PriceRows.Block
import SectionConjecture.LogBound.PriceRows.Coordinates
import SectionConjecture.LogBound.Planning.Charges

/-!
# A receiver test using the prescribed phases

Equation (23.1) and the matched internal row in (23.3).
Use the same level and phase assignment on all markings.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

open Puiseux Schanuel.Presentation Volume RowMean Schanuel.ThermalPrice

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited Parameters.finite arch_prob frost_prob

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ}
  {a : Suite hk b j} {c : Parameters} (r : Roof qbar Set.univ)
  {I : Type} [MeasurableSpace I] (i : I)

open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {pool : Fountain p}
  {u : c.Λ}

/-- The marked comparison at one given level of a receiver,
using its fixed pool of hub phases. -/
structure FrostTest (c : Parameters) (a : Suite hk b j)
    (pool : Fountain p) (u : c.Λ) where
  one : 1 ≤ c.weight u
  slot : a.J ↪ ℕ
  wind : a.J → ℕ+
  W : a.J → ℝ
  x : a.J → ℂ_[p]
  rounded : Rounded a.S (c.weight u) k W
  exactRad : ∀ v, ‖x v‖ = rad a.e W v
  w : ∀ v, a.C v → ℂ_[p]
  scored : ∀ v, (a.T v).Scored (.frost .full) (c.charge b u)
    (c.weight u * ((units hk b j).R / k)) (pool.deluge.ι ∘ w v)

namespace FrostTest

variable (g : FrostTest c a pool u)

/-- The hub values use the same local price across the block. -/
def values (z : Frost c b I p) : Fin a.n → ℝ :=
  fun v => (a.T v).ice a.ι ⟨p, Fact.out⟩ pool.deluge.lift
    (pool.swirl g.slot g.wind g.x) (pool.deluge.ι ∘ g.w v) (price c b u z)

/-- The full marked error and discarded set at this receiver. -/
def test (z : Frost c b I p) :=
  cost {z : Frost c b I p | safe a.s (units hk b j) a.S (c.weight u)
        (JointSampling.prime p) (z.1.1.2.comp a.ι)}
    (fun z => |score (units hk b j).R (g.values z) - a.target r|) a.Z z

/-- The original local moment is taken before imposing the
sheet event. No union over marks or other levels is needed. -/
theorem bound :
    Fund (frostLaw c r b i p) (g.test r) (a.allowance (c.weight u)) :=
  RowTests.receiver (p := ⟨p, Fact.out⟩) a.ι r a.T a.pos a.bounded trivial
    g.one pool g.slot.injective g.wind g.rounded g.exactRad g.scored
    (σ := fun z : Frost c b I p => z.1.1.2.comp a.ι)
    (π := fun _ => price c b u) (fun _ => price_law c r b i u)
    (fun _ _ => rfl) a.one

omit [MeasurableSpace I] in
/-- The actual catalogue entry dominates the error in the
mean over all marks, prior to replacing the hub phases. -/
theorem charge {m : ℕ} {x : Fin m → ℝ} {w A : ℝ} {z : Frost c b I p}
    (t : Fin m) (ht : x t = g.test r z) (hw : 5 * w ≤ A * a.Z) :
    Planning.Charged x w A |score (units hk b j).R (g.values z) - a.target r| :=
  Planning.Charged.matched (z := z)
    (f := fun y => |score (units hk b j).R (g.values y) - a.target r|) t ht hw (abs_nonneg _)

end FrostTest

end
end SectionConjecture.LogBound.PriceRows
