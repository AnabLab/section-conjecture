import SectionConjecture.LogBound.SeedEstimates.ObservedTicket
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets
import SectionConjecture.LogBound.SeedEstimates.RegisteredDisk

/-!
# The moving payment on the observed occurrence

Trmark 155–220, 298–318 and trwindow 92–116. Keep the original ledger
level, chart slots and central instruction through the measured return.
The analytic payment uses the full changes of frame. The resulting
moving program is the prescribed re-reading, including its row family.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable.OnChart

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep
open scoped Grid Alphabet

variable {B : Type} [Fintype B]
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {N bound : ℕ} {F : ∀ b, FrameCover (ι b) N bound}
    {k J ε : ℝ} {v : Moving ι k J ε} {Y : Type}
    {t : TicketTable F v.p v.ℓ v.σ} {written : v.r = t.rows} {q : v.Chart Y}
    (a : t.OnChart written q) (mC : SampleProduct ι v.R v.Y)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = v.ℓ.d)
    (S : Y → ℝ) (ψ : Y → Circle)
    (W : ∀ z, (v.r z).A → ℝ) (hW : ∀ z b, W z ((v.r z).axis b) = ℓ'.S b)
    (phase : ∀ z, (v.r z).A → Circle)
    (hS : ∀ z, S ∘ q.wire z = W z) (hψ : ∀ z x, phase z x = ψ (q.wire z x))

/-- The original arithmetic tickets on the coordinates of the observation. -/
def observed : TicketTable F v.p ℓ' σ' :=
  t.reread ℓ' σ' hd (fun b g h => S ∘ a.wire b g h)
    (a.axis ℓ' S W hW hS) (fun b g h => ψ ∘ a.wire b g h)

local notation "r₀" => observed a ℓ' σ' hd S ψ W hW hS
local notation "obs₀" => HRead.moving (Moving.reread v ℓ' σ' hd W hW phase)

theorem observed_over {U : Type} {hall : U → MarkedSystems.Hall} (frames : ∀ u, SeedFrames (hall u))
    (levels : U → ℕ) (line : B → U) (hledger : t.Over frames levels line) :
    (r₀).Over frames levels line := hledger

include hψ in
/-- Write the observed rows first, so that the paid tours have their
literal letters. The equality is of the entire program, including
the source of its preparation. -/
theorem observed_eq (input : v.m = M5.FrameReset.sample (v.binShift t.representative) mC) :
    let v₀ : Moving ι k J ε := { (obs₀) with m := mC, r := (r₀).rows }
    v₀.reframe (v₀.binShift (r₀).representative) = (obs₀) := by
  intro v₀
  obtain ⟨wires, eq⟩ := a.issued mC ℓ' σ' hd S ψ W hW phase hS hψ input
  let prepared : Family ι v.p ℓ' σ' → Moving ι k J ε := fun z =>
    { (obs₀) with r := z, m := M5.FrameReset.sample (v.binShift t.representative) mC }
  exact (congrArg prepared wires.symm).trans eq

variable [Tangent.Current] {fuel : ThermalData k} (grid : GridW fuel v.temp)
    (diag : ℂ → ℝ → HodgeState.Flags ι v.R) (arg : Spin → ℝ)
    {d₀ d : ∀ b (g : Bin v.R b), Occupied v.p b g → GL (ι b) ℤ_[2]}
    {paid : ∀ b (g : Bin v.R b), Occupied v.p b g → Spin → Smooth (ι b)}
    {L : ℕ} {D : ℝ}

include hψ in
set_option maxHeartbeats 400000 in
/-- Both geometric changes were measured on this ticket. Use the last
one for the actual grades and the finite representative for issuance. -/
theorem registered_eq (input : v.m = M5.FrameReset.sample (v.binShift t.representative) mC)
    (rows : ∀ b g h, RegisteredRow v.p F (r₀).wire (r₀).point (r₀).ticket grid D L
      ((obs₀).marks diag arg) b g h (d₀ b g h) (d b g h) (paid b g h)) :
    let v₀ : Moving ι k J ε := { (obs₀) with m := mC, r := (r₀).rows }
    v₀.reframe (v₀.binShift d) = (obs₀) := by
  intro v₀
  exact (v₀.reframe_binShift_eq d _ ((r₀).reduction rows)).trans
    (a.observed_eq mC ℓ' σ' hd S ψ W hW phase hS hψ input)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable.OnChart
