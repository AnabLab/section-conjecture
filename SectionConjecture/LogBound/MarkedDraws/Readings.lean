import SectionConjecture.LogBound.MarkedDraws.Valid

/-!
# Both divisions at the chosen input

Equations (11.1), (12.3)–(12.5). All three readings at
one request have to use the same local branch.
-/

namespace SectionConjecture.LogBound.MarkedDraws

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
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ)
  {z : P.Label × JointSampling.Arch × (Request (2 * f.π.a) d → JointSampling.Receive p)}
  (h : P.Valid w d z) (ν : Request (2 * f.π.a) d)

open Projection.Geometry AffinePackets.Graph.Extensions

include h in
/-- Restriction of the actual receiver to the marked
field in the packet realizes the requested shift. -/
theorem Packet.record :
    (z.2.2 ν).comp (subq P.point.C.sample.s.L) ∈
      P.readings.event z.1 (fun j => ν.exp j) :=
  h.2 ν

include h in
/-- The same tuple as in the height bound is exponentially
close at every requested offset. -/
theorem Packet.close :
    let τ := (z.2.2 ν).comp (subq P.point.C.sample.s.L)
    let v := r.closedTuple E i P.point.Z.B P.point.C.sample.s
    dist (τ ∘ v) (c.input o.I.u) ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) :=
  (P.point.C.scaled P.readings (P.record w d h ν)).2

include h in
/-- A single representative supplies the input, basis and both
small roots, with the prescribed common offset. -/
theorem Packet.realizes :
    let S := P.point
    let τ := (z.2.2 ν).comp (subq S.C.sample.s.L)
    ∃ (j : S.C.sample.R.reps) (φ : S.C.sample.s.L →ₐ[f.π.F] ℂ_[p])
        (e : Basis (2 * f.π.a) S.T.n (f.π.A.Point ℂ_[p])),
      φ.toRingHom = τ ∧
      τ.comp (algebraMap (Stages.fixedField f E) S.C.sample.s.L) =
        (Stages.fixedField f E).val.toRingHom ∧
      (∀ v, τ (r.closedTuple E i S.Z.B S.C.sample.s v) = S.lifted.eval j (D.inputSlot v)) ∧
      (∀ v, f.π.A.map φ (f.π.A.map (specialization S.C.sample.s) (S.Z.points.b v)) = e.map v) ∧
      f.π.A.map φ (S.Z.points.alternative S.C.sample.s P.readings.shift z.1) =
        S.comparison j + (S.T.shortBasis e).map (reduce S.T.N (fun v => ν.exp v)) ∧
      f.π.A.map φ (S.Z.points.divisionList S.C.sample.s P.readings.shift z.1) =
        down f.π.toProjector (l.T.toChart.point (S.middle j).val) :=
  (P.readings.realizes z.1 (fun v => ν.exp v) _ (P.record w d h ν)).elim fun j h₁ =>
    h₁.elim fun φ h₂ => h₂.elim fun e hj =>
      ⟨j, φ, e, hj.1, hj.2.1, P.point.coordinates (j := j) hj.2.2.1,
        hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.trans (P.point.image j)⟩

end
end SectionConjecture.LogBound.MarkedDraws
