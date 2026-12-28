import SectionConjecture.LogBound.SeedEstimates.TicketTours
import SectionConjecture.LogBound.SeedEstimates.PaymentAtLift

/-!
# Complete a row away from its selected bins

Trcal 114–189 and 207–312. Each block of the measured page reads one
specified grade. Leave the entire function at that grade unchanged.
At every other occupied bin the nominated diagonal can be placed
independently, using the ticket of that bin. Repeated slots therefore
receive the same completion.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters
open scoped Grid Alphabet UpperHalfPlane

attribute [local instance] Arena.Facts.holds

open RootedSweep Construction

variable {B : Type} [Fintype B] {I : B → FI} {R : B → ℕ → Type}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {N det m : ℕ}

set_option maxHeartbeats 400000 in
/-- A completion exists under the finite comparison on the selected
occupied bins alone. The choice off that set is made once per bin. -/
theorem complete_ticket_row
    (F : ∀ j, FrameCover (cols I j) N det) (q : Plan R m)
    (wire : ∀ j (l : Bin R j), Occupied q j l → Wire ⟨FI.of (cols I j), l.r⟩ ℓ σ)
    (pt : ∀ j l occ, TablePoint (F j).G (wire j l occ))
    (ticket : ∀ j l occ, Wire.Ticket (LetterTable.write (wire j l occ) (pt j l occ).rows))
    (diag : ∀ j l, Occupied q j l → Spin → Smooth (cols I j))
    (shift : ∀ j l occ, (wire j l occ).M.G)
    (sel : ∀ j, Bin R j)
    (direct : ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
    (agree : ∀ j (occ : Occupied q j (sel j)),
      (pt j (sel j) occ).ReadsTicket (ticket j (sel j) occ) (shift j (sel j) occ)
        (diag j (sel j) occ) (fun θ =>
          direct j (sel j).r (sel j).g (swirl (ℓ.S true) θ) (rootAngle ℓ θ))) :
    ∃ f : ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j),
      (∀ j, f j (sel j).r (sel j).g = direct j (sel j).r (sel j).g) ∧
      ∀ j l occ, (pt j l occ).ReadsTicket (ticket j l occ) (shift j l occ)
        (diag j l occ) (fun θ => f j l.r l.g (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) := by
  classical
  let loc := fun θ : Spin => (swirl (ℓ.S true) θ, rootAngle ℓ θ)
  have inj : Function.Injective loc := RootedSweep.matched_injective _ ℓ.d
  have one (j : B) (l : Bin R j) :
      ∃ f : ℂ → ℝ → Smooth (cols I j),
        (l = sel j → f = direct j l.r l.g) ∧
        ∀ occ, (pt j l occ).ReadsTicket (ticket j l occ) (shift j l occ)
          (diag j l occ) (fun θ => f (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) := by
    by_cases eq : l = sel j
    · subst l
      exact ⟨_, fun _ => rfl, agree j⟩
    by_cases h : Occupied q j l
    · let action := (ticket j l h).matrix (LetterTable.program (wire j l h) (pt j l h).rows)
      let total := (pt j l h).rows.down (shift j l h)
      obtain ⟨c, hc⟩ := Wire.Letters.lift_level l.r (total * action⁻¹)
      let home := fun θ => placed c (diag j l h θ)
      let read := Function.extend loc home (Function.uncurry (direct j l.r l.g))
      refine ⟨Function.curry read, fun e => (eq e).elim, ?_⟩
      intro occ
      refine (pt j l occ).readsTicket_of_placed (ticket j l occ) (shift j l occ)
        (diag j l occ) _ c ?_ ?_
      · intro θ
        exact inj.extend_apply home (Function.uncurry (direct j l.r l.g)) θ
      · change reduceP l.r c * action = total
        rw [hc, inv_mul_cancel_right]
    · exact ⟨direct j l.r l.g, fun _ => rfl, fun occ => (h occ).elim⟩
  choose f fixed reads using one
  exact ⟨fun j K t => f j ⟨K, t⟩, fun j => fixed j (sel j) rfl, reads⟩

end SectionConjecture.LogBound.SeedEstimates.M5
