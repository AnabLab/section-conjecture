import SectionConjecture.LogBound.SeedEstimates.IssuedRows
import SectionConjecture.LogBound.BoundaryCosts.PaidPair

/-!
# The price of the marked roster supplies room at the original bins

Trcal 114–189 and 207–312. Read the existing price at one occurrence
of each occupied bin. The visit hypotheses are applied before making
any new choice of chart, marking change or angular flag.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix Construction Schanuel.ThermalPrice
open scoped Grid Alphabet UpperHalfPlane

/-- The finite enumeration of the band has no effect on the margin. -/
theorem wireOnBand.room {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]
    (w : Wire ⟨Groups.FI.of b.n, b.R⟩ ℓ σ) (u : w.Letters)
    (room : (wireOnBand b w u).1.Room) : w.Room := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact room

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (u : ∀ b g h, (w b g h).Letters)

/-- The room and convergence needed for the wire motion use the very
same entry that later pays for the paired calibration. -/
theorem rowFamily.room_of_price [OriginalSpaceLaws] [Arena.Facts]
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {bill : WireCost} {η G A J err D H c t M : ℝ} {m n₀ jets h d : ℕ}
    (price : Paired.PricedEntry ι bill η G A J err D H c t M m n₀ jets h d F)
    (issue : ∀ b g occ, (w b g occ).Issued F.k D H c t M m n₀ jets)
    (holes : ∀ b g occ, (w b g occ).S.C.holes.card ≤ h) :
    PricedRim (rowFamily p w u) bill F.k η G A J M d ∧
    ∀ b g occ, (w b g occ).Room ∧ (w b g occ).Wet := by
  obtain ⟨⟨issued⟩, card, _⟩ :=
    rowFamily.issued (ι := ι) p w u issue holes (fun _ _ _ => Nat.zero_le _)
  have rim := price.2 (rowFamily p w u) issued card
  refine ⟨rim, ?_⟩
  rintro b g ⟨j, rfl⟩
  have room := wireOnBand.room (band ι p (b, j)) (w b _ ⟨j, rfl⟩) (u b _ ⟨j, rfl⟩)
    (rim.price.room (b, j))
  exact ⟨room, Wire.wet_of_room _ room⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
