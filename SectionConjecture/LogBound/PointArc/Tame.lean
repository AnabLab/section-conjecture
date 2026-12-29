import SectionConjecture.LogBound.PointArc.Prices

/-!
# Zero time slope at the selected prime

Proof-Displacement §3. Sufficiently small positive-degree coefficients
pay for division by the initial value without increasing the time slope.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MarkedCharts
open scoped Classical

variable {I L K : Type} [Field K] (c : ℕ → K) (ι : I ↪ L)
  (t b : I) (n : ℕ)
open Real
variable {p : Nat.Primes} {σ : K →+* completedAt (some p)}
  {h : L → ℝ} {N : ℕ}

theorem tame_loss (hc : c 0 ≠ 0) (hN : ¬ p.val ∣ N) :
    exp (-loss c (some p) σ N) = min 1 ‖σ (c 0)‖ := by
  have h₀ : 0 < ‖σ (c 0)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hc)
  rw [loss, LocalEstimates.Facet.wild_coprime hN, mul_zero, zero_add,
    map_inv₀, norm_inv, log_inv]
  rcases le_total 1 ‖σ (c 0)‖ with h | h
  · rw [min_eq_left h, max_eq_left (neg_nonpos.mpr (log_nonneg h)), neg_zero, exp_zero]
  · rw [min_eq_right h, max_eq_right (neg_nonneg.mpr (log_nonpos h₀.le h)),
      neg_neg, exp_log h₀]

theorem priced_at_prime (hc : c 0 ≠ 0) (hN : ¬ p.val ∣ N)
    (hb : max 0 (log ‖σ (c 0)⁻¹‖) ≤ h (ι b)) (ht : 0 ≤ h (ι t))
    (hp : ∀ m : ℕ, 0 < m → m ≤ n → ‖σ (c m)‖ ≤ min 1 ‖σ (c 0)‖) :
    Priced c ι t b n (some p) σ N h := by
  refine ⟨?_, Or.inl ⟨by simp, ht, ?_⟩⟩
  · simpa [charge, loss, LocalEstimates.Facet.wild_coprime hN] using hb
  · rwa [tame_loss c hc hN]

/-- At other places use the common exponential bound on the coefficients. -/
theorem priced_of_geometric {v : Option Nat.Primes} {ψ : K →+* completedAt v} {B : ℝ}
    (hb : charge c n v ψ N ≤ h (ι b))
    (ht : B + charge c n v ψ N ≤ h (ι t))
    (hp : ∀ m : ℕ, 0 < m → m ≤ n → ‖ψ (c m)‖ ≤ exp (B * m)) :
    Priced c ι t b n v ψ N h :=
  ⟨hb, Or.inr ⟨B, ht, hp⟩⟩

end
end SectionConjecture.LogBound.PointArc
