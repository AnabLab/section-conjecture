import SectionConjecture.LogBound.FlagChanges.Offset
import SectionConjecture.LogBound.MarkedLimits.Branch

/-!
# The displacement on one and the same receiver

Proposition 12.1 (`prop:two`) and Lemma 20.2 (`lem:nominated`). Use the basis and the division points recovered from that receiver.
-/

namespace SectionConjecture.LogBound.FlagChanges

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

variable {F : Prescription D} {e : Level r E B t d R F i}
  {sel : ℕ → ℕ} {u : (e.stage.T.retain sel).experiment.Outcome}
open AffinePackets.Graph.Extensions

open Projection.Geometry

open MarkedLimits ShortTranslations

variable {ν : Request (2 * f.π.a) d}

variable {j : e.pkt.point.C.sample.R.reps}
  {φ : e.pkt.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p]}
  {β : Basis (2 * f.π.a) e.pkt.point.T.n (f.π.A.Point ℂ_[p])}

/-- Translate the chosen common root to the arc division point
at the same representative and with the marked short basis. -/
def Connected {n : ℕ} (e : Level r E B t d R F i) (sel : ℕ → ℕ)
    (u : (e.stage.T.retain sel).experiment.Outcome)
    (j : e.pkt.point.C.sample.R.reps) (φ : e.pkt.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
    (β : Basis (2 * f.π.a) e.pkt.point.T.n (f.π.A.Point ℂ_[p]))
    (z : Fin (2 * f.π.a) → ZMod (2 ^ n)) : Prop :=
  let S := e.pkt.point
  Offset (S.T.shortBasis β)
    (f.π.A.map φ (S.Z.points.alternative S.C.sample.s e.pkt.readings.shift
      (e.basePoint sel u).2.1)) (S.comparison j) z

/-- The marked sample determines the first digits, simultaneously
for every compatible extension of the displacement. -/
theorem digits (hv : Seen e sel u ν j φ β) {n : ℕ}
    {z : Fin (2 * f.π.a) → ZMod (2 ^ n)} (hz : Connected e sel u j φ β z) :
    Agrees (r.level i) ν z :=
  agreement hz hv.2.2.2.2.1 e.pkt.point.shortLevel.symm.dvd

end
end SectionConjecture.LogBound.FlagChanges
