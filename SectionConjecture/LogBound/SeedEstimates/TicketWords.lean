import SectionConjecture.LogBound.SeedEstimates.FixedPattern
import SectionConjecture.LogBound.SeedEstimates.FixedFeeds
import SectionConjecture.LogBound.SeedEstimates.PageProgram

/-!
# The opening at a ticket and the feeds on its normalized page

Trmark 194–211, 298–318 and 372–378. The change from the original
zero frame enters the opening even if the step on the issued wire
is trivial. A trivial step fixes the ordered program, including the
two cyclic choices and every occurrence of a seed feed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups
open HodgeState Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters RootedSweep
open scoped Grid Alphabet

/-- Read the full opening from the raw central ticket, the issued ticket and
the original opening. The hypothesis is the comparison before the return. -/
theorem opening_word {ι : Type} [Fintype ι] [DecidableEq ι] {K : Region}
    {G : GL ι ℤ_[2]} {issued raw : GL ι (Word K)}
    (change : ∀ V Q, reduceP K (Q * (G * V)⁻¹) * issued = reduceP K (Q * V⁻¹) * raw)
    (A : GL ι ℤ_[2]) :
    reduceP K G = issued * raw⁻¹ ∧
      reduceP K (G * A) = issued * raw⁻¹ * reduceP K A := by
  have step := change 1 G
  simp only [mul_one, mul_inv_cancel, map_one, one_mul, inv_one] at step
  have eq : reduceP K G = issued * raw⁻¹ := by rw [step, mul_inv_cancel_right]
  exact ⟨eq, by rw [map_mul, eq]⟩

variable {B : Type} [Fintype B] {I : B → Type} [∀ j, DecidableEq (I j)] [∀ j, Fintype (I j)]
    {R : B → ℕ → Type} {m N det : ℕ} {F : ∀ j, FrameCover (I j) N det}
    {p : Plan R m} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (s : TicketTable F p ℓ σ)

variable [Tangent.Current] {s}
    {d : ∀ b g h, Wire.ReservedPick (LetterTable.write (s.wire b g h) (s.point b g h).rows)}

/-- On any prescribed page the normalized table retains the very same
source feeds and pattern. This is equality of the full moving programs. -/
theorem FixedPattern.on_page (hp : s.FixedPattern d) {J ε : ℝ}
    (budget : Budget I m GridInputs.cap.width J
      (wireAmplitude I m J GridInputs.cap) ε)
    (b : CentralBand) (w : ℕ) (D : FI)
    {sh : BlockShape} {A : PairedData} (page : BlockPage I R sh A)
    (φ : Pattern A.X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ) :
    let v := Moving.ofPage budget b w D page p φ probe t s.rows
    v.reframe (v.binShift s.representative) = v := by
  intro v
  exact v.reframe_binShift_one s.representative fun j l h =>
    (s.reduce_representative j l h).trans (hp.matrix_eq_one j l h)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
