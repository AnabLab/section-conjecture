import SectionConjecture.LogBound.MarkedAgreement.Plan
import SectionConjecture.LogBound.MarkedAgreement.Pull
import SectionConjecture.LogBound.MarkedJets.Matrix

/-!
# One algebraic list at every requested offset

Use the common input and the division identity to apply the finite coefficient theorem at (12.5).
-/

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower Packet.positive

open MarkedCentres MarkedTransfer
variable {A : MarkedJets.Preparation T z}

open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
variable (X : Plan s c A) {P : Packet r E D B W t i q} {a : P.Label}
  (C : Centre P a H) (w : qbar →+* ℂ_[p]) {ν : Fin (2 * f.π.a) → ℤ}
  (hi : X.Included E) (hg : W ⊆ X.guard D)
  (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)

/-- The full receiver tuple at one representative. Its root
is the one in the actual packet, taken at the prescribed depth. -/
def localEntries (P : Packet r E D B W t i q) (u : σ → l.T.R) (z : ρ → l.T.R)
    (j : P.point.C.sample.R.reps) : Slots σ ρ f.π.a → ℂ_[p] :=
  ((D.evaluate (P.point.lifted.eval j) z).divide l.sectionAtZero (2 ^ r.level i)
    (P.point.middle j).val).entries u

include hi hg hw in
omit [IsAlgClosed k] in
/-- At any representative realizing the record, the original
input and division identities force every scalar coordinate.
The finite coefficient condition is fixed before the packet. -/
theorem Plan.entry_eq (j : P.point.C.sample.R.reps)
    (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
    (he : φ.toRingHom = w.comp (subq P.point.C.sample.s.L))
    (hin : ∀ v, (w.comp (subq P.point.C.sample.s.L))
      (r.closedTuple E i P.point.Z.B P.point.C.sample.s v) =
      P.point.lifted.eval j (D.inputSlot v))
    (hp : f.π.A.map φ (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a) =
      down f.π.toProjector (l.T.toChart.point (P.point.middle j).val)) :
    (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j := by
  refine X.works D (X.minimal D) (w.comp C.ext.toQ)
    (fun v hv => C.on_ground w hw v ((show E ≤ Stages.fixedField f E from le_sup_left) (hi.1 v hv)))
    (C.on_base w hw)
    C.v.g (P.point.lifted.eval j) (hg (P.point.lifted.inside P.point.admissible j))
    (fun v => (C.receiver_input w v).trans (hin v)) (r.level i) (C.g.q _)
    (P.point.middle j).val (C.g.divides _) ?_ (C.g.allowed _ _)
    (pull (P := f.π.toProjector) C.ext.toQ w φ _ _ _ C.ordinary_point he hp)
  rw [Stages.Selected.middle, Stages.Mark.Lifted.root, B.point_root]
  rfl

end
end SectionConjecture.LogBound.MarkedAgreement
