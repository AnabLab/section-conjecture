import SectionConjecture.LogBound.MarkedLimits.Complex
import SectionConjecture.LogBound.RowAssembly.Retain

/-!
# The complex location along every retained schedule

The open box is fixed at each list depth, so that conditioning
uses the original probabilities of §23.8.
-/

namespace SectionConjecture.LogBound.MarkedLimits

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


open RowAssembly.Lists

variable {a : Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha hc z).plan.experiments sel).s.Schedule)

/-- A working chart system that shrinks with the list depth.
There is no restriction on how slowly the depth may increase. -/
def Contracts (a : Lists r E D B t d R) : Prop :=
  ∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ m in atTop, (a.F m).U ⊆ S

/-- The complex point attached to the original alternative at
each retained scale. -/
def location (i : ℕ) := centre (retained u i) (thin u i) (result u i)

/-- The shift of two in the register schedule preserves growth
of the list depth. -/
theorem depths : Tendsto (fun i => u.depth (i + 2)) atTop atTop :=
  u.grows.comp (tendsto_add_atTop_nat 2)

/-- The same location works for every replica, lift and
request. Convergence is along the entire retained schedule. -/
theorem converges (h : Contracts a) : Tendsto (location u) atTop (𝓝 0) := by
  intro S hS
  change ∀ᶠ i in atTop, location u i ∈ S
  filter_upwards [(depths u).eventually (h S hS)] with i hi
  exact hi (inside (retained u i) (thin u i) (result u i))

end
end SectionConjecture.LogBound.MarkedLimits
