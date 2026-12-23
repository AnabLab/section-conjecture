import SectionConjecture.LogBound.PriceRows.Block
import SectionConjecture.LogBound.PriceRows.Coordinates
import SectionConjecture.LogBound.Planning.Charges

/-!
# A complex test on the original embeddings

Equations (23.1)–(23.3), §23.8. Integrate at each label
before imposing the working condition.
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

/-- Each mark uses the same embedding, but it can have its own
angle projections, base scalars and scored variables. -/
structure ArchTest (c : Parameters) (a : Suite hk b j) where
  slots : Fin a.n → Angles c.ordinary c.privateDim (Fintype.card a.J)
  w : ∀ v, a.C v → ℂ
  scored : ∀ v, (a.T v).Scored .arch (units hk b j).lam
    ((units hk b j).R / k) (w v)

namespace ArchTest

variable (g : ArchTest c a)

/-- The actual vector of complex log volumes on the original
tuple, with all root slots retained. -/
def values (z : Arch c b I) : Fin a.n → ℝ :=
  fun v => (a.T v).picture a.ι a.e a.S (g.w v)
    (colors c b (g.slots v) (Fintype.equivFin a.J).symm z)

/-- The error test includes its full discarded set. -/
def test (z : Arch c b I) :=
  cost {z : Arch c b I | safe a.s (units hk b j) a.S 1 none (z.1.1.2.comp a.ι)}
    (fun z => |score (units hk b j).R (g.values z) - a.target r|) a.Z z

/-- A single application of the joint comparison. All marks
use the same local prices, and only their separate angular
marginals are needed. -/
theorem bound :
    Fund (archLaw c r b i) (g.test r) (a.allowance 1) :=
  RowMean.arch a.ι r a.T a.pos a.bounded a.roots g.scored
    (σ := fun z : Arch c b I => z.1.1.2.comp a.ι)
    (π := fun v => colors c b (g.slots v) (Fintype.equivFin a.J).symm)
    (fun v => colors_law c r b i (g.slots v) (Fintype.equivFin a.J).symm)
    (fun _ _ => rfl) a.one

omit [MeasurableSpace I] in
/-- The quantity to be charged in the catalogue is the error
of the entire mean. The discarded set is charged as a failure. -/
theorem charge {m : ℕ} {x : Fin m → ℝ} {w A : ℝ} {z : Arch c b I}
    (t : Fin m) (ht : x t = g.test r z) (hw : 5 * w ≤ A * a.Z) :
    Planning.Charged x w A |score (units hk b j).R (g.values z) - a.target r| :=
  Planning.Charged.matched (z := z)
    (f := fun y => |score (units hk b j).R (g.values y) - a.target r|) t ht hw (abs_nonneg _)

end ArchTest

end
end SectionConjecture.LogBound.PriceRows
