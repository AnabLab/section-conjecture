import SectionConjecture.LogBound.PointArc.Displacement

/-!
# Displacement prices for ordinary scalar coordinates

Proof-Displacement §3 and Proof-OrdinaryRun §6. Account for
division by the unrooted centre before taking the radical.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MarkedCharts
open scoped Classical

variable {I L K : Type} [Field K] [Fintype I] (c : ℕ → K) (ι : I ↪ L)
  (e : L → ℕ+) (t b : I) (n : ℕ)
open Real
variable [Fintype L] {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : L → ℝ}
  {N : ℕ}

/-- The required discount for the additive displacement. -/
def loss (v : Option Nat.Primes) (σ : K →+* completedAt v) (N : ℕ) : ℝ :=
  max 0 (10 * wild v N + log ‖σ (c 0)⁻¹‖)

/-- Cost of summing the nonconstant terms and the error at infinity. -/
def charge (v : Option Nat.Primes) (σ : K →+* completedAt v) (N : ℕ) : ℝ :=
  loss c v σ N + if v = none then log ((n : ℝ) + 2) else 0

/-- The moving substitution can use the same time slope. At a finite
place sufficiently small coefficients allow the time slope to be zero. -/
structure Priced (v : Option Nat.Primes) (σ : K →+* completedAt v)
    (N : ℕ) (h : L → ℝ) : Prop where
  error : charge c n v σ N ≤ h (ι b)
  time : (v ≠ none ∧ 0 ≤ h (ι t) ∧
      ∀ m : ℕ, 0 < m → m ≤ n → ‖σ (c m)‖ ≤ exp (-loss c v σ N)) ∨
    ∃ B : ℝ, B + charge c n v σ N ≤ h (ι t) ∧
      ∀ m : ℕ, 0 < m → m ≤ n → ‖σ (c m)‖ ≤ exp (B * m)

theorem bill_change (hp : Priced c ι t b n v σ N h) :
    Bill e v σ h 0 (-loss c v σ N) (change c ι e t b n) := by
  refine MovingGates.Subst.bill_powered_arc_pay ι t b n (tail c)
    (le_max_left _ _) (by simp [tail]) hp.error ?_
  rcases hp.time with ⟨hv, ht, hc⟩ | ⟨B, ht, hc⟩
  · exact Or.inl ⟨hv, ht, fun m hm hn => by
      simpa only [tail, ite_eq_right hm.ne'] using hc m hm hn⟩
  · exact Or.inr ⟨B, ht, fun m hm hn => by
      simpa only [tail, ite_eq_right hm.ne'] using hc m hm hn⟩

theorem bill_relative (hc : c 0 ≠ 0) (hp : Priced c ι t b n v σ N h) :
    Bill e v σ h 0 (-10 * wild v N) (relative c ι e t b n) := by
  have h₀ : 0 < ‖σ (c 0)⁻¹‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (inv_ne_zero hc))
  have he := (bill_C (e := e) (h := h) (σ := σ) (x := (c 0)⁻¹) (b := log ‖σ (c 0)⁻¹‖)
    (exp_log h₀).ge).mul (bill_change c ι e t b n hp)
  rw [add_zero] at he
  refine he.mono_b ?_
  have hh : 10 * wild v N + log ‖σ (c 0)⁻¹‖ ≤ loss c v σ N := le_max_right _ _
  linarith

end
end SectionConjecture.LogBound.PointArc
