import SectionConjecture.LogBound.MarkedCentres.Field
import SectionConjecture.LogBound.MarkedJets.Roots

/-!
# One reference branch per alternative

Use (12.3)–(12.4) at offset zero for each fixed record. Its
intermediate division point is the one on the selected disk.
No contemporaneous draw is used to make this choice.
-/

namespace SectionConjecture.LogBound.MarkedCentres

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
open scoped EmbeddingLaw
attribute [local instance] Packet.ground Packet.tower

variable (P : Packet r E D B W t i q) (a : P.Label)

private theorem exists_mem {Y : Type} [MeasurableSpace Y] {μ : MeasureTheory.Measure Y}
    (A : ReceiverCost.Event μ) : A.set.Nonempty := by
  by_contra h
  have hp := A.pos
  rw [Set.not_nonempty_iff_eq_empty.mp h] at hp
  simp at hp

/-- The reference branch supplies the projection and the
undivided input simultaneously for a fixed alternative. -/
def Matches (j : P.point.C.sample.R.reps) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p]) : Prop :=
  φ.toRingHom.comp (algebraMap (Stages.fixedField f E) P.point.C.sample.s.L) =
    (Stages.fixedField f E).val.toRingHom ∧
  (∀ b, φ (r.closedTuple E i P.point.Z.B P.point.C.sample.s b) =
    P.point.lifted.eval j (D.inputSlot b)) ∧
  f.π.A.map φ (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a) =
    down f.π.toProjector (l.T.toChart.point (P.point.middle j).val)

omit [IsAlgClosed k] [CharZero k] in
/-- Choose one reference at offset zero from (12.3), before
drawing any of the complex or local rotations. -/
theorem branch : ∃ (j : P.point.C.sample.R.reps) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ_[p]),
    φ.toRingHom ∈ P.readings.event a 0 ∧ Matches P a j φ := by
  have hn : (P.readings.event a 0).Nonempty :=
    exists_mem (ReceiverCost.received P.point.C P.readings a 0 P.size)
  refine hn.elim fun τ ht => ?_
  refine (P.readings.realizes a 0 τ ht).elim fun j h₁ =>
    h₁.elim fun φ h₂ => h₂.elim fun _ hj => ?_
  refine ⟨j, φ, ?_, ?_⟩
  · rw [hj.1]
    exact ht
  · exact ⟨by rw [hj.1]; exact hj.2.1, fun b =>
      (DFunLike.congr_fun hj.1 _).trans (P.point.coordinates (j := j) hj.2.2.1 b),
      hj.2.2.2.2.2.trans (P.point.image j)⟩

end
end SectionConjecture.LogBound.MarkedCentres
