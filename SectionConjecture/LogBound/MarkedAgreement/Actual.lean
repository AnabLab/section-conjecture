import SectionConjecture.LogBound.MarkedDraws.Readings

/-!
# Receiver data with a specified representative

Proposition 12.1. Retain both division identities along with the basis and original input.
-/

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open SAV Filter Topology AV Marking AffinePackets Fibres SmallDivision
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts Arith
open MarkedDraws AffinePackets.Graph.Extensions Projection.Geometry
attribute [local instance] Packet.ground Packet.tower Packet.positive

/-- The entire reading of one marked sample at the given offset,
without any extra coefficient or row hypotheses. -/
def Actual (P : Packet r E D B W t i q) (a : P.Label) (ν : Fin (2 * f.π.a) → ℤ)
    (w : qbar →+* ℂ_[p]) (j : P.point.C.sample.R.reps) : Prop :=
    let τ := w.comp (subq P.point.C.sample.s.L)
    ∃ (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
        (e : Marking.Basis (2 * f.π.a) P.point.T.n (f.π.A.Point ℂ_[p])),
      φ.toRingHom = τ ∧
      τ.comp (algebraMap (Stages.fixedField f E) P.point.C.sample.s.L) =
        (Stages.fixedField f E).val.toRingHom ∧
      (∀ v, τ (r.closedTuple E i P.point.Z.B P.point.C.sample.s v) =
        P.point.lifted.eval j (D.inputSlot v)) ∧
      (∀ v, f.π.A.map φ (f.π.A.map (specialization P.point.C.sample.s)
        (P.point.Z.points.b v)) = e.map v) ∧
      f.π.A.map φ (P.point.Z.points.alternative P.point.C.sample.s P.readings.shift a) =
        P.point.comparison j + (P.point.T.shortBasis e).map (Marking.reduce P.point.T.N ν) ∧
      f.π.A.map φ (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a) =
        down f.π.toProjector (l.T.toChart.point (P.point.middle j).val)

variable {P : Packet r E D B W t i q} {a : P.Label}
  (w : qbar →+* ℂ_[p]) {ν : Fin (2 * f.π.a) → ℤ}
  (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)

include hw in
/-- Obtain the reading at any receiver in the event, without
assuming that its offset is zero. -/
theorem reading : ∃ j, Actual P a ν w j := by
  refine (P.readings.realizes a ν _ hw).elim fun j h₁ =>
    h₁.elim fun φ h₂ => h₂.elim fun e hj => ?_
  exact ⟨j, φ, e, hj.1, hj.2.1, P.point.coordinates (j := j) hj.2.2.1,
    hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.trans (P.point.image j)⟩

end
end SectionConjecture.LogBound.MarkedAgreement
