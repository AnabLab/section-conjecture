import SectionConjecture.LogBound.MarkedSelection.Boxes

/-!
# A common working neighbourhood for all conjugate charts

Proof-GroundFields §4. At one fixed list depth allow a separate
neighbourhood for every prepared copy and every complex embedding
of its field of coefficients. Intersect them **before** choosing
the working box. An accepted embedding then lies in each chart,
even the ones used only to bound the negative trace.
-/

set_option autoImplicit false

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

namespace Opens

variable {ι : Type} [Finite ι] (V : ι → Opens D)

/-- Both local conditions can depend on the whole finite family. -/
def joint : Opens D where
  W := ⋂ i, (V i).W
  near := iInter_mem.mpr fun i => (V i).near
  V := ⋂ i, (V i).V
  zero := iInter_mem.mpr fun i => (V i).zero

omit [NumberField f.π.F] in
theorem joint_local (i : ι) : (joint V).W ⊆ (V i).W :=
  Set.iInter_subset _ i

/-- Use the identical working set and box in each component. -/
def component (w : Working (joint V)) (i : ι) : Working (V i) :=
  ⟨w.U, w.inside.trans (Set.iInter_subset _ i), w.atZero, w.w⟩

variable (w : Working (joint V)) (P : Packet r E D B W t i w.w.q)

omit [NumberField f.π.F] in
/-- A *single* extension of the selected ring homomorphism works
for every branch, at this very label and sample. -/
theorem accepted_all (a : P.Label) (s₀ : P.point.C.sample.s.L →+* ℂ)
    (h : accepted (W := w.U) P.point.Z.points P.point.C.sample.s P.readings.shift a s₀) :
    ∃ t : P.point.C.sample.s.L →ₐ[f.π.F] ℂ, t.toRingHom = s₀ ∧
      ∀ y, points f.π.A ℂ (f.π.A.map t
        (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a)) ∈ (V y).V := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨t, ht, Set.mem_iInter.mp (w.inside hx)⟩

end Opens
end
end SectionConjecture.LogBound.MarkedSelection
