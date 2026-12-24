import SectionConjecture.LogBound.MarkedLimits.Schedule
import SectionConjecture.LogBound.MarkedLimits.Branch
import SectionConjecture.LogBound.MarkedLimits.Precision

/-!
# The retained receiver points

The same representative realizes the marked input and
the two local divisions at each request.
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

open AV.Local Counterexample.Original.Charts Projection.Geometry

/-- A receiver index, its field embedding and its torsion
basis, chosen at once for the whole retained schedule. -/
def receiver (i : ℕ) (ν : Request (2 * f.π.a) d) :=
  pick (retained u i) (thin u i) (result u i) ν

/-- Index in the original sequence, with the completion
of the list as in Section 23.8. -/
abbrev index (i : ℕ) := a.index (u.index (i + 2)) (u.depth (i + 2))

/-- Completion does not affect the limit of the scales. -/
theorem grows : Tendsto (index u) atTop atTop := by
  have he : index u = fun i => u.index (i + 2) := funext fun i => genuine u (i + 2)
  rw [he]
  exact u.asc.tendsto_atTop.comp (tendsto_add_atTop_nat 2)

/-- The lift of the original algebra at the chosen receiver.
It is evaluated on the representative giving the requested offset. -/
def evaluated (i : ℕ) (ν : Request (2 * f.π.a) d) : D.S →ₐ[k] ℂ_[p] :=
  (retained u i).pkt.point.lifted.eval (receiver u i ν).j

/-- Uniform for every request and every fixed finite set of
regular functions on the original algebra. -/
theorem estimates (L : Finset D.S) :
    ∀ᶠ i in atTop,
      let ε := Real.exp (-r.accuracy (index u i) / 2)
      Near L D.localPoint (retained u i).pkt.point.Q.ambient ε ∧
      ∀ ν, Near L D.localPoint (evaluated u i ν) ε := by
  filter_upwards [(grows u).eventually (precise r D L)] with i hi
  exact ⟨hi.1 _, fun ν => hi.2 _ ((retained u i).pkt.point.lifted.close (receiver u i ν).j)⟩

/-- All the local evaluations of the original algebra approach
the same point, even for a changing request. -/
theorem specializes (ν : ℕ → Request (2 * f.π.a) d) :
    Tendsto (fun i => (evaluated u i (ν i) : D.S → ℂ_[p])) atTop
      (𝓝 (D.localPoint : D.S → ℂ_[p])) := by
  have ht : Tendsto (fun i => Real.exp (-r.accuracy i)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp r.accuracy_grows)
  intro W hW
  change ∀ᶠ i in atTop, (evaluated u i (ν i) : D.S → ℂ_[p]) ∈ W
  filter_upwards [(grows u).eventually (D.inside hW ht)] with i hi
  exact hi _ ((retained u i).pkt.point.lifted.close (receiver u i (ν i)).j)

end
end SectionConjecture.LogBound.MarkedLimits
