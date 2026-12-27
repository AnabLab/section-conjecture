import SectionConjecture.LogBound.PriceChange.ArithmeticMoving

/-!
# Reading a common charge at the receiver

Proof-InternalSpecialization §1 and trmean 190–255. Use the price of a
single constituent of the collected slot. A kept sampling coordinate can
be free even when the main slope is nonzero at the selected prime.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.NumberTheory.Transcendence PeriodBounds Arith Schanuel Presentation
open HodgeBounds HodgeBounds.FourierGates VolumeComparison Puiseux MarkedCharts MovingGates
open scoped Classical
open OAI.AlgebraicGeometry.ZilberPink.Transport

variable {K : Type} [Field K] [NumberField K]


namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- Recover the two alternatives for the slope in the common convergence test.
The zero slope test on a new variable is on the main slope itself.
The cusp is always charged. -/
theorem receiver_pass (φ : K →+* qbar) (D : ℕ) {v : Option Nat.Primes}
    (ω : qbar →+* completedAt v) (r : p.A → ℝ)
    (hnew : ∀ j, j ≠ p.axis false → j ≠ p.axis true →
      ∀ o : Emb qbar, p.v.h o j = p.v.s o)
    (h : ∀ j, (p.wireBudget φ D).h v (ω.comp φ) j < r j / 2) (j : p.A) :
    p.v.s.press φ (Emb.ofCompleted v (ω.comp φ)) < r j / 2 ∨
      (j = p.axis true ∧ 0 < r j ∧ ∀ o : Emb qbar, o.base = v → p.w.h o (some 0) = 0) := by
  have hb := h j
  change (if j ∈ p.zeroSlots v then 0 else p.v.s.press φ (Emb.ofCompleted v (ω.comp φ))) <
    r j / 2 at hb
  split at hb
  next hz =>
    have h0 (o : Emb qbar) (ho : o.base = v) : p.v.h o j = 0 :=
      p.zeroSlots_spec o j (by rw [ho]; exact hz)
    by_cases hσ : j = p.axis true
    · refine Or.inr ⟨hσ, by linarith only [hb], fun o ho => ?_⟩
      rw [← p.fits.slope_kept o _ p.js, ← p.sample, ← hσ]
      exact h0 o ho
    have hc : j ≠ p.axis false := fun e =>
      p.cusp_not_mem_zeroSlots v ((e.trans p.cusp) ▸ hz)
    left
    refine (p.v.s.press_le_comp φ ω).trans_lt ?_
    rw [← hnew j hc hσ, h0 _ rfl]
    exact hb
  next => exact Or.inl hb

end Wire
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
