import SectionConjecture.LogBound.ShutterPairs.Offset

/-!
# Offsets for the two actual changes of centre

Pocode 148–193. One bound for each cutoff pays for the forward
and inverse gates and vanishes at the selected prime.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterPairs

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open LocalEstimates.Facet (Rate rate_infinity rate_wild rate_abs_log)
open ScalarGates ArcGates

variable {N : ℕ} [NeZero N] (A : Type) [Fintype A] (D : ℕ) {v : Option Nat.Primes}

variable {K : Type} [Field K] {θ c₂ ρ : K}
  (σ : K →+* completedAt v)

omit [NeZero N] in
private theorem root_logs (h₂ : c₂ ^ N = 2) :
    (N : ℝ) * log ‖σ c₂‖ ≤ |log ‖σ 2‖| ∧
      (N : ℝ) * log ‖σ c₂⁻¹‖ ≤ |log ‖σ 2‖| := by
  rw [map_inv₀, norm_inv, log_inv, mul_neg, ← log_pow, ← norm_pow, ← map_pow, h₂]
  exact ⟨le_abs_self _, neg_le_abs _⟩

private theorem mid_logs (hρ : ρ ^ N = 1 + θ) :
    (N : ℝ) * (log ‖σ ρ‖ + infinity v / N) ≤ |log ‖σ (1 + θ)‖| + infinity v ∧
      (N : ℝ) * (log ‖σ ρ⁻¹‖ + infinity v / N) ≤ |log ‖σ (1 + θ)‖| + infinity v :=
  ⟨sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_offset_root_sub (σ := σ) hρ)),
    sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_offset_root_inv_sub (σ := σ) hρ))⟩

theorem offset_zero {p : Nat.Primes} {σ : K →+* completedAt (some p)}
    (hN : ¬ p.val ∣ N) (h₂ : ‖σ 2‖ = 1) (hθ : ‖σ (1 + θ)‖ = 1) : offset A D N θ (some p) σ = 0 := by
  have hw := LocalEstimates.Facet.wild_coprime hN
  have hi : infinity (some p) = 0 := by simp [infinity]
  simp only [offset, charge, unitCost, rampCost, frameCost, projCost, cycCost, transCost, hw,
    hi, h₂, hθ, log_one, abs_zero, mul_zero, zero_mul, add_zero, ite_self]

open scoped Classical
variable [NumberField K] {S : Shape} {step : Bool → S.Code} {i : S.Q} {D₁ D₂ : ℕ}
    {L : Type} {e : L → ℕ+} {s : GrowthBudget K e}

/-- Offsets paid separately at the two cutoffs cover both directions. -/
theorem Pays.of_offset (h₂ : c₂ ^ N = 2) (hρ : ρ ^ N = 1 + θ)
    (h₁ : ∀ v σ, offset (S.active (step false) i) D₁ N θ v σ ≤ s.b v σ)
    (h₂' : ∀ v σ, offset (S.active (step true) i) D₂ N θ v σ ≤ s.b v σ) :
    Pays step i D₁ D₂ N c₂ ρ s := by
  constructor <;> intro v σ
  · exact (cost_le _ _ (abs_nonneg _) (add_nonneg (abs_nonneg _) (infinity_nonneg v))
      (root_logs σ h₂).2 (mid_logs σ hρ).1 (by rw [add_assoc])).trans (h₁ v σ)
  · exact (cost_le _ _ (add_nonneg (abs_nonneg _) (infinity_nonneg v)) (abs_nonneg _)
      (mid_logs σ hρ).2 (root_logs σ h₂).1 (by rw [add_comm, add_assoc])).trans (h₁ v σ)
  · exact (cost_le _ _ (add_nonneg (abs_nonneg _) (infinity_nonneg v)) (abs_nonneg _)
      (mid_logs σ hρ).2 (by rw [mul_zero]; exact abs_nonneg (log ‖σ 2‖))
      (by rw [add_comm, add_assoc])).trans (h₂' v σ)
  · exact (cost_le _ _ (abs_nonneg _) (add_nonneg (abs_nonneg _) (infinity_nonneg v))
      (by rw [mul_zero]; exact abs_nonneg (log ‖σ 2‖)) (mid_logs σ hρ).1
      (by rw [add_assoc])).trans (h₂' v σ)

end
end SectionConjecture.LogBound.ShutterPairs
