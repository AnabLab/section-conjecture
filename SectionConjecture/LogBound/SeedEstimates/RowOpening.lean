import SectionConjecture.LogBound.SeedEstimates.OpeningTicket
import SectionConjecture.LogBound.GeneratingLine.SourceDisk

/-!
# Choose the opening on the original ordered lift

Trmark 194–212, 370–395. The line and the desk are read on the
same algebraic row. The initial ticket is the one on the given
closed sheet, even when the instruction already translates it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open RootedSweep ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds
open HodgeBounds.PuiseuxBounds (Room)
open CircleSeed.GeometricTree.Ordinary
open scoped Grid Alphabet

local instance rowOpeningDigit : Digit := ⟨2, Nat.prime_two⟩
variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N det bound : ℕ}
    {A : TensorPresentation O I} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {π : T → d.hall.Pt}
    {mark : Placement d.M.line P (fun t => (π t).toRingHom)}
    (frame : NamedFrame (J := d.hall) (C := d.M.line) (π := π) A d.legs.arm mark N det bound) (cov : IsCoveringMap π)
    {Tag : Type} (V : Tag → Set T)
    {ℓ : PrescribedBranch ℂ} {τ : qbar →+* ℂ} {K : Region}
    {wire : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ τ} (point : TablePoint frame wire) [IsDomain wire.S.A]

set_option maxHeartbeats 400000 in
/-- The opening and the translation are independent of the later
observation. The supplied chart fixes the frames at the tip. -/
theorem row_opening (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {H : Hall} (u : SectionPorts H O) (h : H.A →+* E)
    (a m : ∀ j, (O.t j).ι → E) (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ =
      p (Polynomial.C (a j i) + Polynomial.X * Polynomial.C (m j i)))
    (base : ∀ j i, a j i = h ((u.face j).ψ ((O.B j).face.X i)))
    (slope : ∀ j i, m j i = h (u.slope j i))
    (σ₀ : qbar →+* ℂ) (row : d.base.B →+* qbar)
    (ground : ∀ x : k, σ₀ (row (d.base.base (f (MvPolynomial.C x)))) = σ x)
    (y : H.Mark) (read : H.eval y = σ₀.comp (row.comp (d.base.base.comp h)))
    (origin : point.β = row.comp d.M.D.toSpread)
    (r : Room wire.S.c wire.M.F wire.M.e) (whole : FullRoom r)
    (δ : r.E →+* qbar) (hδ : r.Over wire.M.q δ)
    (issued : ArchSlice.Wire.Ticket (LetterTable.write wire point.rows)) :
    let raw := SectionPorts.originalTicket (F := frame.cover (π := π) cov V) point r δ hδ
    ∃ B G, u.OpeningOn (F := frame.cover (π := π) cov V)
      point y σ₀ r δ hδ raw issued B G := by
  intro raw
  let : Algebra (Polynomial d.M.A.R) d.hall.A := d.M.D.param
  exact SectionPorts.opening_from_disk (F := frame.cover (π := π) cov V)
    u point y σ₀ r whole δ hδ raw issued rfl d.M.D.ev d.u
    ((σ₀.comp row).comp d.M.A.incl) origin
    (d.source_disk hc u h a m incl line base slope σ₀ row ground y read)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
