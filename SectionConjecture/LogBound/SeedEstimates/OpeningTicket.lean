import SectionConjecture.LogBound.SeedEstimates.DeskOpening
import SectionConjecture.LogBound.SeedEstimates.TicketReading

/-!
# The issued opening on the observed row

Trmark 194–212, 370–395. The full opening is fixed at the algebraic
row. The recorded action on the closed vertex and the change of
matrix survive observation of that same row.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open RootedSweep GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds MovingGates
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance openingTicketDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w}
    {H : Hall} {d : SectionPorts H F.O} {p : H.Mark} {σ₀ : qbar →+* ℂ}

/-- The unshifted ticket comes from the actual sheet over the
closed vertex. The letter assignment preserves the first position. -/
def originalTicket (a : TablePoint F.G w) (r : Room w.S.c w.M.F w.M.e)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ) :
    ArchSlice.Wire.Ticket (LetterTable.write w a.rows) :=
  let m := RoomEndpoint.liftThrough w.M w.U r δ hδ
  ArchSlice.Wire.Ticket.ofCentral (LetterTable.write w a.rows) a.centre a.arc
    ⟨m.marking, m.isMixed⟩

/-- This comparison is made on the specified original closed sheet.
The measured frame acts on the left of the inverse of `G * B`. -/
def OpeningOn (d : SectionPorts H F.O) (a : TablePoint F.G w) (p : H.Mark)
    (σ₀ : qbar →+* ℂ) (r : Room w.S.c w.M.F w.M.e)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows))
    (B G : GL I ℤ_[2]) : Prop :=
  ∃ _ : ConnectedSpace (PrimeSpectrum r.D),
    FullRoom r ∧ RoomCap.Reads r ∧
    raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking ∧
    d.AtOpening (F := F) a p σ₀ r δ ℓ.d B ∧
    w.M.F.push (a.table.deck (ArithmeticSystem.toDigitRing a.n G))
      raw.central.1 = issued.central.1 ∧
    ∀ F' Q, reduceP K (Q * (G * F')⁻¹) * issued.matrix (LetterTable.program w a.rows) =
      reduceP K (Q * F'⁻¹) * raw.matrix (LetterTable.program w a.rows)

/-- Once the page comparison has been made, the measured crossing
needs only the existence of the original room on this row. -/
def OpeningTicket (d : SectionPorts H F.O) (a : TablePoint F.G w) (p : H.Mark)
    (σ₀ : qbar →+* ℂ) (issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows))
    (B G : GL I ℤ_[2]) : Prop :=
  ∃ (r : Room w.S.c w.M.F w.M.e) (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)),
    d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G

/-- Use the same opening in the subsequent measured comparison. -/
theorem OpeningOn.ticket {r : Room w.S.c w.M.F w.M.e}
    {δ : r.E →+* qbar} {hδ : r.Over w.M.q δ}
    {raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {B G : GL I ℤ_[2]} (o : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G) :
    d.OpeningTicket (F := F) a p σ₀ issued B G := ⟨r, δ, hδ, raw, o⟩

/-- Compare the translation with the push of the original zero
vertex at the full issued level, before projecting to the band. -/
theorem OpeningOn.deck_eq {r : Room w.S.c w.M.F w.M.e}
    {δ : r.E →+* qbar} {hδ : r.Over w.M.q δ}
    {raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {B G : GL I ℤ_[2]} (o : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G)
    {g : w.M.G} (act : w.M.F.push g
      (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking = issued.central.1) :
    a.table.deck (ArithmeticSystem.toDigitRing a.n G) = g := by
  obtain ⟨_, _, _, written, _, push, _⟩ := o
  rw [← written] at act
  let step : w.M.G := raw.step
  have h : a.table.deck (ArithmeticSystem.toDigitRing a.n G) * step = g * step :=
    (raw.factor (t := issued.central) issued.carries push).symm.trans
      (raw.factor (t := issued.central) issued.carries act)
  exact mul_right_cancel h

set_option maxHeartbeats 400000 in
/-- The disk and its coefficient equations are read at the original
embedding. The projection to the ordered line is specified separately. -/
theorem opening_from_disk (d : SectionPorts H F.O) (a : TablePoint F.G w)
    (p : H.Mark) (σ₀ : qbar →+* ℂ) [IsDomain w.S.A]
    (r : Room w.S.c w.M.F w.M.e) (whole : FullRoom r)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows))
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    {R : Type} [CommRing R] [Algebra (Polynomial R) F.J.A] (ev : F.J.A →+* R)
    (b : TupleIndex F.O → F.J.A) (χ : R →+* ℂ)
    {β : F.J.A →+* qbar} (origin : a.β = β)
    (disk : χ.comp ev = σ₀.comp β ∧
      (χ.comp ev).comp (algebraMap F.J.E F.J.A) = algebraMap F.J.E ℂ ∧
      ReadsTuple (J := F.J) (withArcs F.O (d.arcs p)) b χ ∧
      ∃ (Z : Set (TupleIndex F.O → ℂ)) (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
        Nonempty (DiskLift (J := F.J) ev F.C b χ Z η) ∧
        ∀ e, Nonempty (TupleDisk (O := withArcs F.O (d.arcs p)) (J := F.J)
          b F.f F.G.cusp ev Z ρ η e)) :
    ∃ B G, d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G := by
  have : IsDomain r.D := SheetAlgebras.isDomain r
  obtain ⟨start, fixed, read, Z, ρ, η, hr, he, ⟨lift⟩, disks⟩ := disk
  obtain ⟨B, G, reads, opening, push, change⟩ :=
    desk_opening (F := F) a d p σ₀ r δ whole hδ raw issued written
      (start.trans (congrArg σ₀.comp origin.symm)) (disks ℓ.d).some hr he lift fixed read
  rw [← written] at push
  exact ⟨B, G, inferInstance, whole, reads, written, opening, push, change⟩

variable {B G : GL I ℤ_[2]}

/-- Reread the very same original sheet and the translated ticket.
In particular the full deck comparison at issue still applies to
the measured wire, with no new choice of a raw marking. -/
theorem OpeningOn.reread {r : Room w.S.c w.M.F w.M.e}
    {δ : r.E →+* qbar} {hδ : r.Over w.M.q δ}
    {raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    (t : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (W : w.A → ℝ) (hW : ∀ j, W (w.axis j) = ℓ'.S j) (phase : w.A → Circle) :
    d.OpeningOn (F := F) (a.reread (F := F) ℓ' σ' hd W hW phase) p σ₀ r δ hδ
      ⟨raw.central, raw.step, raw.carries⟩ ⟨issued.central, issued.step, issued.carries⟩ B G := by
  obtain ⟨conn, whole, reads, atZero, start, push, change⟩ := t
  refine ⟨conn, whole, reads, atZero, ?_, push, change⟩
  have keep : d.AtOpening (F := F) a p σ₀ r δ ℓ'.d B := by
    rw [hd]
    exact start
  exact keep

/-- The observation changes the fields that determine the displacements.
It preserves the section and its action on the original frame. -/
theorem OpeningTicket.reread {issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    (t : d.OpeningTicket (F := F) a p σ₀ issued B G)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
    (W : w.A → ℝ) (hW : ∀ j, W (w.axis j) = ℓ'.S j) (phase : w.A → Circle) :
    d.OpeningTicket (F := F) (a.reread (F := F) ℓ' σ' hd W hW phase) p σ₀
      ⟨issued.central, issued.step, issued.carries⟩ B G := by
  obtain ⟨r, δ, hδ, raw, o⟩ := t
  exact (o.reread ℓ' σ' hd W hW phase).ticket

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
