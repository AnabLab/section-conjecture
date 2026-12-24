import SectionConjecture.LogBound.ThermalSamples.Grid
import SectionConjecture.LogBound.MarkedSelection.Conditions

/-!
# Adding template conditions to a costed cloud

Sections 17, 21 and 23. The observations in the two template
laws have to be made on the same samples as the row estimates.
Install them before taking the experiment, keeping every report
on its original support.
-/

namespace SectionConjecture.LogBound.TestedSelection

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection


open RowAssembly ThermalSamples CostedLists MarkedSelection
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {F : Prescription D} (q : Pair p R) (e : Level r E B t d R F i)

/-- The exceptional sets, row functions and deterministic
conditions are unchanged. The template list grows by one. -/
def enlarged : Cloud F.w e.pkt d e.params R F.count :=
  { e.cloud with T := prepend F.w e.pkt d e.params R q e.cloud.T }

/-- The previous probes, evaluated on the same points. The
payment proof only refers to the original row lists. -/
def reports : (enlarged q e).Catalogue where
  I := e.reports.I
  small := e.reports.small
  length := e.reports.length
  report j n i :=
    let a := e.reports.report j n i
    ⟨a.a, a.strike, a.Rp, a.Rc, a.weight, a.allowance, a.read, a.paid⟩

/-- Keep the packet and the entire cloud of the given level. -/
def install : Level r E B t d R F i := ⟨e.pkt, e.params, enlarged q e, reports q e⟩

/-- The complex and receiver observations are now tested. -/
theorem equipped : Equipped (install q e) q :=
  includes F.w e.pkt d e.params R q e.cloud.T

/-- Same filter, offsets, slopes and exceptional mass. -/
theorem checks [HasFullValueGroup] {pool : Fountain p} {env : Envelope}
    (h : Checks e.cloud pool env) : Checks (install q e).cloud pool env := by
  obtain ⟨L, hn, hl, ht, hk, he⟩ := h
  exact ⟨L, hn, hl, prepend_vanishes F.w e.pkt d e.params R q hl ht, hk, he⟩

end
end SectionConjecture.LogBound.TestedSelection
