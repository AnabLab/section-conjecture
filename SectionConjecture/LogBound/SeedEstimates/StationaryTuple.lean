import SectionConjecture.LogBound.SeedEstimates.StationaryOrigin
import SectionConjecture.LogBound.GeneratingLine.TupleMotion
import SectionConjecture.LogBound.GeneratingLine.PointWindow

/-!
# The corrected stationary origin at an intermediate desk mark

Trmark 194–212 and 426–433. At an intermediate point we need only
the section equations. The local disk may shrink afresh at each such
point since it supplies a stationary cap and no sampled estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts Polynomial CuspLine
open CircleSeed.GeometricTree.Ordinary.SectionPorts

/-- All systems of arms giving the ordered open maps may use the same
desk reading. The corrected origins retain the specified squares. -/
def StationaryFor {O : VariationTuple} {H : Hall} {C : Cage H} (hc : C.cusp)
    (x : H.A →+* ℂ) (α : ∀ j, Arc (O.B j)) (ports : ∀ j, Pass C.W (O.U j)) : Prop :=
  ∀ {n : ℕ+} (arms : ∀ j, Arm (rooted C hc n) (O.B j) n),
    (∀ j, (projection C hc n).comp (ports j).ψ = (arms j).sq.openMap) →
      StationaryAt (O := O) x α ports arms

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

set_option maxHeartbeats 400000 in
/-- Keep the ordered line and the projected open maps of the measured
arms. At the intermediate mark the original two sections specify the
arc data and hence give a stationary origin on these same squares. -/
theorem stationary_at (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (pt : d.base.B →+* ℂ) (χ : d.M.A.R →+* ℂ) (eq : χ = pt.comp d.M.A.incl)
    (fixed : (χ.comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ)
    (a m : ∀ j, (O.t j).ι → E) (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (a j i) + X * C (m j i)))
    (α : ∀ j, Arc (O.B j))
    (ha : ∀ j i, pt (d.base.base (a j i)) = (α j).b i)
    (hm : ∀ j i, pt (d.base.base (m j i)) = (α j).slope i) :
    StationaryFor (O := O) (H := d.hall) (C := d.M.line) d.zero
      (χ.comp d.M.D.ev) α d.legs.arm := by
  intro n arms maps
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let : Algebra.Etale d.M.A.R[X] d.hall.A := d.M.D.etale
  obtain ⟨K, x, ε, δ, r, he, hδ, hr, ref, _, read, disks⟩ :=
    tuple_anchor (O := O) (F := F) (c := c) (J := d.hall)
      (d.line hc) d.field d.zero_axis d.on_face d.zero
      d.M.D.zero χ fixed d.M.A.chart d.M.A.etale
  have lift := (read 0 (Metric.mem_closedBall_self he.le)).2.2
  rw [ref] at lift
  obtain ⟨A⟩ := disks α n
  obtain ⟨a', m', aff, ha', hm'⟩ := d.sections a m incl line
  refine stationary_origin A hr hδ lift.some fixed a' m' aff ?_ ?_ arms maps
  · intro j i
    rw [eq, RingHom.comp_apply, ha', ha]
  · intro j i
    rw [eq, RingHom.comp_apply, hm', hm]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
