import SectionConjecture.LogBound.MarkedSelection.Boxes
import SectionConjecture.LogBound.MarkedLimits.Precision

/-!
# Specialization and construction of a single list

Proposition 12.1, Lemma 12.2 and the individual bills of §23.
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

variable (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
  (B : Disk l.T ℂ_[p]) (t d : ℕ) (R : Roof qbar Set.univ) (place : Reverse.Place p)
  (g : Frame D)

/-- The costed tests together with all the extra information
needed about the particular rows and reports. The precision
requirement may vary with list depth. -/
def Prepared (i : ℕ) (z : Level r E B t d R g.plan i) : Prop :=
  let _ := place.valuation
  Accurate r D g.format.watch i ∧ Checks z.cloud place.phases g.format.env

/-- Build the rows at one late scale, given a packet already
meeting the finite accuracy requirements. The geometric
condition `Q` specifies which reports, parameters and cloud
are wanted for the later comparisons. -/
def Fill (Q : ∀ i, Level r E B t d R g.plan i → Prop) : Prop :=
  let _ := place.valuation
  ∀ᶠ i in atTop, Accurate r D g.format.watch i →
    ∀ P : Packet r E D B g.want.W t i g.work.w.q, ∃ z : Content g d R P,
      Checks z.cloud place.phases g.format.env ∧ Q i z.level

variable {r E B t d R place g}

/-- Each admissible depth admits late experiments with the
prescribed content. The choice of the packet need not solve
the problem of bounding any of the rows. -/
theorem late (h : Ready r E B t D)
    {Q : ∀ i, Level r E B t d R g.plan i → Prop} (hf : Fill r E B t d R place g Q) :
    ∀ᶠ i in atTop, ∃ z : Level r E B t d R g.plan i,
      Prepared r E B t d R place g i z ∧ Q i z := by
  let _ := place.valuation
  filter_upwards [h.late g.plan, precise r D g.format.watch, hf] with i hp hq her
  obtain ⟨P⟩ := hp
  obtain ⟨z, hc, hz⟩ := her hq P
  exact ⟨z.level, ⟨hq, hc⟩, hz⟩

end
end SectionConjecture.LogBound.MarkedSelection
