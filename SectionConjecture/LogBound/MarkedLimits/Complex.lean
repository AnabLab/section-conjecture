import SectionConjecture.LogBound.RowAssembly.Outcome

/-!
# The actual complex embedding at a marked level

Proposition 12.1 and §20. Use the same alternative as the
receivers, before making any private rotation.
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


variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

/-- The marked division point on the sample field itself.
This is used before any further extension for the lifts. -/
def division : f.π.A.Point e.pkt.point.C.sample.s.L :=
  e.pkt.point.Z.points.divisionList e.pkt.point.C.sample.s e.pkt.readings.shift
    (e.basePoint sel u).2.1

/-- The complex embedding on this very field, with the
prescribed ground structure and the working condition. -/
theorem archimedean :
    ∃ φ : e.pkt.point.C.sample.s.L →ₐ[f.π.F] ℂ,
      φ.toRingHom = (e.basePoint sel u).2.2.1.comp (subq e.pkt.point.C.sample.s.L) ∧
      points f.π.A ℂ (f.π.A.map φ (division e sel u)) ∈ F.U :=
  (e.valid sel u).1

/-- Restrict the actual infinite place to the marked field. -/
def arch := (archimedean e sel u).choose

/-- The restriction agrees on every element of the field. -/
theorem arch_eq : (arch e sel u).toRingHom =
    (e.basePoint sel u).2.2.1.comp (subq e.pkt.point.C.sample.s.L) :=
  (archimedean e sel u).choose_spec.1

/-- Complex location on the fixed model. -/
def centre := points f.π.A ℂ (f.π.A.map (arch e sel u) (division e sel u))

/-- This is the point entering every replica and request. -/
theorem inside : centre e sel u ∈ F.U := (archimedean e sel u).choose_spec.2

end
end SectionConjecture.LogBound.MarkedLimits
