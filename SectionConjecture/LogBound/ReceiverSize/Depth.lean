import SectionConjecture.LogBound.ReceiverSize.Control

/-!
# Logarithmic bounds from arithmetic depths

Proof-OrdinaryRun §§6–9. Take the full mesh powers before using
the depth, so that changing the mesh does not change the bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PadicSchanuel Encoding EncodingParameters Groups Real
open ReceiverRamp

variable {p : Nat.Primes} {L : Type} {N : ℕ}

theorem log_power {z : L → completedAt (some p)} {e : L → ℕ+} {W : L → ℝ} {i : L}
    (hz : ‖z i‖ = rad e W i) : log ‖z i ^ (e i : ℕ)‖ = -W i := by
  rw [norm_pow, hz, log_pow, rad, log_exp]
  have he : ((e i : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Rounding on the receiver grid preserves a bound on depth
independent of the weight, provided the weight is at least one. -/
theorem rounded_le {S W : L → ℝ} {A k C : ℝ} (hA : 1 ≤ A) (hk : 2 ≤ k)
    (hw : Rounded S A k W) {i : L} (hS : 0 ≤ S i) (hi : S i ≤ C) :
    |W i| ≤ 2 * C := by
  have ha : 0 < A := by linarith
  have h0 := div_nonneg hS ha.le
  have h₁ : 1 / (2 * k) ≤ 1 :=
    (div_le_iff₀ (by linarith : 0 < 2 * k)).mpr (by linarith)
  have h₂ := (hw i).trans (mul_le_of_le_one_left h0 h₁)
  have h₃ := (div_le_self hS hA).trans hi
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith

/-- The same constant works for every coefficient extension, choice of
roots, embedding and mesh with bounded depths at the two ramp axes.
No depth bound on any other axis is needed here. -/
theorem fixed_of_radii {F : Type} [Field F] [NumberField F] {V : FI}
    (p : Nat.Primes) (y : V.α → F) (t : F) (g : EncodingParameters) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {K L : Type} [Field K] {N : ℕ}
      (l : Ramp L p N) (ι : F →+* K) (σ : K →+* completedAt (some p))
      (P : V.α → K), (∀ i, P i ^ N = ι (y i)) → ∀ W : L → ℝ,
      ‖l.z l.u₀‖ = rad l.e W l.u₀ → ‖l.z l.u‖ = rad l.e W l.u →
      |W l.u₀| ≤ C → |W l.u| ≤ C → Control (ι t) l σ P g B := by
  obtain ⟨B, hB, h⟩ := fixed p y t g C
  refine ⟨B, hB, ?_⟩
  intro K L _ N l ι σ P hP W h₀ h₁ hd hl
  apply h l ι σ P hP
  · rwa [log_power h₀, abs_neg]
  · rwa [log_power h₁, abs_neg]

end
end SectionConjecture.LogBound.ReceiverSize
