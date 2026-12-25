import SectionConjecture.LogBound.MarkedSelection.Selection
import SectionConjecture.LogBound.MarkedLimits.Local

/-!
# The same rows after selection

The thinning, schedule and receiver branches refer to the
same levels as the coefficient and precision estimates.
-/

namespace SectionConjecture.LogBound.MarkedSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction


open CostedLists MarkedLimits

open RowAssembly.Lists

variable {g : ℕ → Frame D}
  {Q : ∀ m i, Level r E B t d R (g m).plan i → Prop}
  {place : Reverse.Place p}
  (v : Selection r E B t d R place g Q)
  {ha : r.Affine} {z : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha v.costs z).plan.experiments sel).s.Schedule)

namespace Selection

/-- The row condition on the original choice holds verbatim on
each retained packet. There is no transport of representatives. -/
theorem kept (i : ℕ) :
    Q (u.depth (i + 2)) (MarkedLimits.index u i) (retained u i) :=
  v.satisfies _ _ (v.lists.allowed_index _ _)

/-- The complex center used for the rotating products approaches
the origin on the full schedule. -/
theorem toward (hn : Narrows g) : Tendsto (location u) atTop (𝓝 0) :=
  converges u (v.contracts hn)

/-- Growing finite families of functions on the original ring,
with exponential precision at every retained scale. This uses the
accuracy condition imposed before choosing the packets. -/
theorem watched (i : ℕ) :
    let L := (g (u.depth (i + 2))).format.watch
    let ε := Real.exp (-r.accuracy (MarkedLimits.index u i) / 2)
    AV.Local.Near L D.localPoint (retained u i).pkt.point.Q.ambient ε ∧
    ∀ ν, AV.Local.Near L D.localPoint (evaluated u i ν) ε := by
  have hi := (v.estimates _ _ (v.lists.allowed_index (u.index (i + 2))
    (u.depth (i + 2)))).1
  exact ⟨hi.1 _, fun ν => hi.2 _ ((retained u i).pkt.point.lifted.close (receiver u i ν).j)⟩

end Selection

end
end SectionConjecture.LogBound.MarkedSelection
