import SectionConjecture.LogBound.SeedEstimates.BandReread
import SectionConjecture.LogBound.SeedEstimates.TicketReading

/-!
# The same ticket and the same chart at every repeated occurrence

Trchoice 348–425 and trmark 189–220. Identify the indices of the
issued wire before a reading is chosen. Pull the new depths and
phases from the chart along those very embeddings.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep
open scoped Grid Alphabet

variable {B : Type}
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    {F : ∀ b, FrameCover (ι b) N bound} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (r : TicketTable F p ℓ σ)


/-- Coordinate identifications independent of the new reading. -/
theorem slots :
    ∃ τ : ∀ z : B × Fin n, (r.rows z).A ≃ (r.wire z.1 (p.bin z) ⟨z.2, rfl⟩).A,
    ∃ axes : ∀ z t, τ z ((r.rows z).axis t) = (r.wire z.1 (p.bin z) ⟨z.2, rfl⟩).axis t,
    ∀ (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = ℓ.d)
      (W : ∀ b g h, (r.wire b g h).A → ℝ)
      (hW : ∀ b g h t, W b g h ((r.wire b g h).axis t) = ℓ'.S t)
      (phase : ∀ b g h, (r.wire b g h).A → Circle),
      (fun z : B × Fin n => (r.rows z).reread ℓ' σ' hd
        (W z.1 (p.bin z) ⟨z.2, rfl⟩ ∘ τ z)
        (fun t => (congrArg _ (axes z t)).trans (hW z.1 (p.bin z) ⟨z.2, rfl⟩ t))
        (phase z.1 (p.bin z) ⟨z.2, rfl⟩ ∘ τ z)) =
        (r.reread ℓ' σ' hd W hW phase).rows := by
  have atSlot (z : B × Fin n) := wireOnBand.reread (band ι p z) (r.wire z.1 (p.bin z) ⟨z.2, rfl⟩)
    (r.point z.1 (p.bin z) ⟨z.2, rfl⟩).rows
  choose τ axes read using atSlot
  exact ⟨τ, axes, fun ℓ' σ' hd W hW phase => funext fun z =>
    read z ℓ' σ' hd _ (hW z.1 (p.bin z) ⟨z.2, rfl⟩) (phase z.1 (p.bin z) ⟨z.2, rfl⟩)⟩

variable [Fintype B] {k J ε : ℝ} {v : Moving ι k J ε} {Y : Type}

variable (t : TicketTable F v.p v.ℓ v.σ) (written : v.r = t.rows)

/-- One fixed coordinate map, before the chart or the new reading. -/
def coord (written : v.r = t.rows) (z : B × Fin v.N) :
    (v.r z).A ≃ (t.wire z.1 (v.p.bin z) ⟨z.2, rfl⟩).A :=
  (Equiv.cast (congrArg (fun f : Family ι v.p v.ℓ v.σ => (f z).A) written)).trans
    (t.slots.choose z)

variable (q : v.Chart Y)

/-- The chart uses the coordinate map of this very table, with one
embedding per occupied bin and both active axes in their original order. -/
structure OnChart where
  wire : ∀ b g h, (t.wire b g h).A ↪ Y
  active : ∀ b g h a, wire b g h ((t.wire b g h).axis a) = q.axis a
  same : ∀ z x, q.wire z x = wire z.1 (v.p.bin z) ⟨z.2, rfl⟩ (t.coord written z x)

namespace OnChart

variable {t written q} (a : t.OnChart written q)
    (ℓ' : PrescribedBranch ℂ) (σ' : qbar →+* ℂ) (hd : ℓ'.d = v.ℓ.d)
    (S : Y → ℝ) (ψ : Y → Circle)
    (W : ∀ z, (v.r z).A → ℝ) (hW : ∀ z b, W z ((v.r z).axis b) = ℓ'.S b)
    (phase : ∀ z, (v.r z).A → Circle)
    (hS : ∀ z, S ∘ q.wire z = W z) (hψ : ∀ z x, phase z x = ψ (q.wire z x))

include hS hW in
/-- An occupied bin has a slot, even when the total table may be empty. -/
theorem axis (b) (g : Bin v.R b) (h : Occupied v.p b g) (u : Bool) :
    S (a.wire b g h ((t.wire b g h).axis u)) = ℓ'.S u := by
  rw [a.active]
  obtain ⟨j, _⟩ := h
  rw [← q.active (b,j)]
  exact (congrFun (hS (b,j)) _).trans (hW (b,j) u)

include hψ in
/-- Read each address of the occurrence through its original slot,
using the exact replacement depths and phases. -/
theorem chart_rows :
    (v.reread ℓ' σ' hd W hW phase).moving.r =
      (t.reread ℓ' σ' hd (fun b g h => S ∘ a.wire b g h)
        (a.axis ℓ' S W hW hS) (fun b g h => ψ ∘ a.wire b g h)).rows := by
  cases v
  dsimp only at t written
  subst written
  rw [← t.slots.choose_spec.choose_spec]
  funext z
  dsimp only [Moving.reread, HRead.moving]
  congr 1
  · rw [← hS z]
    funext x
    exact congrArg S (a.same z x)
  · funext x
    exact (hψ z x).trans (congrArg ψ (a.same z x))

end OnChart

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.TicketTable
