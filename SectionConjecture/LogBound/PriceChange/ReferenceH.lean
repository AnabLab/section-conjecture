import SectionConjecture.LogBound.SeedEstimates.TicketWords
import SectionConjecture.LogBound.PriceChange.IssueRow

/-!
# One ordered page for a belt of registered H readings

Trmark 194–211, 298–318. Fix the page and its issued pattern before
reading any row. The registered wires on each mark give the moving
program on that page. Comparing the geometric diagrams to the chosen
reference, and identifying its integral bases, are separate steps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.HRead

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups
open HodgeState Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters RootedSweep
open scoped Grid Alphabet

variable {B : Type} [Fintype B] {I : B → Type} [∀ j, Finite (I j)]
    {T : B → ℕ → Type} {m : ℕ} {J ε : ℝ}
    {Sd : Type} {hall : Sd → MarkedSystems.Hall} {frames : ∀ t, SeedFrames (hall t)}
    {levels : Sd → ℕ} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

set_option maxHeartbeats 400000 in
/-- Apply the last comparison of the reference page on the actual registered
family. The branch and the wires may vary with the mark. Both the ordered
pattern and the feeds on the page are common to the entire belt. -/
theorem registered_page
    (budget : Budget I m GridInputs.cap.width J (wireAmplitude I m J GridInputs.cap) ε)
    (b : CentralBand) (w : ℕ) (D : FI)
    {sh : BlockShape} {A : PairedData} (page : BlockPage I T sh A)
    (plan : Seating.Plan T m) (φ : Pattern A.X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (z : ℝ)
    (anchor : ArchSlice.Family I plan ℓ σ) :
    let v := Moving.ofPage budget b w D page plan φ probe z anchor
    ∀ {Λ Ξ : Type} [Fintype Λ] (read : Ξ → Σ h : HRead v, h.moving.Chart Λ)
      (reg : ∀ i, HRead.Registered frames levels (read i)) (i : Ξ),
      let _ := (reg i).decEq
      let _ := (reg i).fintype
      let u := (read i).1.moving
      let tab := (reg i).table
      u = Moving.ofPage budget b w D page plan φ probe z tab.rows ∧
        u.reframe (u.binShift tab.representative) = u ∧
        u.m = SamplePages.moving b w D page.blocks (φ.pre page.order) := by
  intro v Λ Ξ _ read reg i
  let _ := (reg i).decEq
  let _ := (reg i).fintype
  let _ := Tangent.Edge.current
  let build := fun rows : ArchSlice.Family I plan (read i).1.ℓ (read i).1.σ =>
    Moving.ofPage budget b w D page plan φ probe z rows
  refine ⟨congrArg build (reg i).written, ?_, rfl⟩
  let stable := fun rows =>
    (build rows).reframe ((build rows).binShift (reg i).table.representative) = build rows
  exact Eq.mpr (congrArg stable (reg i).written)
    ((reg i).fixed.on_page budget b w D page φ probe z)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.HRead
end
