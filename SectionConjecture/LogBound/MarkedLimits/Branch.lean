import SectionConjecture.LogBound.MarkedLimits.Complex

/-!
# Recover the local observations on the same marked field

The actual alternative of Proposition 12.1 at each receiver,
including the basis, the offset and the complex division point.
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

open Projection.Geometry

variable (ν : Request (2 * f.π.a) d)

/-- Check the identities at one sample, one index among the
lifts and one restricted embedding. In particular the basis
on the short torsion is the restriction of the marked basis. -/
def Seen (j : e.pkt.point.C.sample.R.reps)
    (φ : e.pkt.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
    (b : Basis (2 * f.π.a) e.pkt.point.T.n (f.π.A.Point ℂ_[p])) : Prop :=
  let S := e.pkt.point
  let τ := ((e.basePoint sel u).2.2.2 ν).comp (subq S.C.sample.s.L)
  φ.toRingHom = τ ∧
  τ.comp (algebraMap (Stages.fixedField f E) S.C.sample.s.L) =
    (Stages.fixedField f E).val.toRingHom ∧
  (∀ v, τ (r.closedTuple E i S.Z.B S.C.sample.s v) = S.lifted.eval j (D.inputSlot v)) ∧
  (∀ v, f.π.A.map φ (f.π.A.map (specialization S.C.sample.s) (S.Z.points.b v)) = b.map v) ∧
  f.π.A.map φ (S.Z.points.alternative S.C.sample.s e.pkt.readings.shift
    (e.basePoint sel u).2.1) =
      S.comparison j + (S.T.shortBasis b).map (reduce S.T.N (fun v => ν.exp v)) ∧
  f.π.A.map φ (division e sel u) =
    down f.π.toProjector (l.T.toChart.point (S.middle j).val)

/-- The representative for this receiver, on the same marked
alternative as at infinity. -/
def AtIndex (j : e.pkt.point.C.sample.R.reps) : Prop :=
  ∃ φ b, Seen e sel u ν j φ b

/-- Recover the branch from the successful draw. This choice
does not depend on a cloud index, replica or rotation. -/
theorem realized : ∃ j, AtIndex e sel u ν j :=
  Packet.realizes F.w e.pkt d (e.valid sel u) ν

/-- A chosen representative with the complete test attached. -/
structure Pick (e : Level r E B t d R F i) (sel : ℕ → ℕ)
    (u : (e.stage.T.retain sel).experiment.Outcome) (ν : Request (2 * f.π.a) d) where
  j : e.pkt.point.C.sample.R.reps
  seen : AtIndex e sel u ν j

/-- Use this branch at every subsequent cloud index. -/
def pick : Pick e sel u ν :=
  ⟨(realized e sel u ν).choose, (realized e sel u ν).choose_spec⟩

end
end SectionConjecture.LogBound.MarkedLimits
