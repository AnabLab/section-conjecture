import SectionConjecture.LogBound.SeedEstimates.TicketSlots
import SectionConjecture.LogBound.SeedEstimates.FixedPayment

/-!
# The original preparation after the change of observation

Trmark 189–220 and trchoice 348–425. The observer can change the
field embedding, branch and displayed coordinates. The change on
the central sample is still the one computed at issue.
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

include hψ in
/-- The re-read moving entry is literally the issued central program
with the lifts from the ticket table, on precisely these chart rows. -/
theorem issued (input : v.m = M5.FrameReset.sample (v.binShift t.representative) mC) :
    let r := t.reread ℓ' σ' hd (fun b g h => S ∘ a.wire b g h)
      (a.axis ℓ' S W hW hS) (fun b g h => ψ ∘ a.wire b g h)
    let obs := (v.reread ℓ' σ' hd W hW phase).moving
    let centre : Moving ι k J ε := { obs with m := mC }
    centre.r = r.rows ∧ centre.reframe (centre.binShift r.representative) = obs := by
  intro r obs centre
  refine ⟨a.chart_rows ℓ' σ' hd S ψ W hW phase hS hψ, ?_⟩
  exact congrArg (fun m : SampleProduct ι v.R v.Y => { obs with m := m }) input.symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable.OnChart
