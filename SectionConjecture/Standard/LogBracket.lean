import SectionConjecture.Standard.LogAdjoin
import SectionConjecture.Standard.MatrixDirections
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-!
# Closure of matrix logarithms under the Lie bracket

The bracket of two logarithms is approximated by a normalized difference of
conjugate logarithms. A congruence modulo `p ^ (2*k)` before normalization
leaves a congruence modulo `p ^ k` after dividing by `p ^ k`.
-/

namespace SectionConjecture.Standard.CompactRoots

section Ring

variable {R Γ : Type*} [Ring R] [Group Γ]

private theorem cong_sub {n : ℕ} {a b c d : R} (h : Cong n a b) (h' : Cong n c d) :
    Cong n (a - c) (b - d) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  refine ⟨u - v, ?_⟩
  rw [smul_sub]
  abel

private theorem cong_conj_sub {u v X Y : R} {n : ℕ} (huv : u * v = 1)
    (hu : Cong (n * n) (1 + n • X) u) :
    Cong (n * n) (n • (X * Y - Y * X)) (u * Y * v - Y) := by
  have hu₁ : Cong n 1 u := (show Cong n 1 (1 + n • X) from ⟨X, rfl⟩).trans
    (hu.mono (dvd_mul_right n n))
  have hv : Cong n 1 v := by
    have h := hu₁.mul_right v
    rw [one_mul, huv] at h
    exact h.symm
  have h₁ : Cong (n * n) (n • (X * Y - Y * X)) (n • ((X * Y - Y * X) * v)) := by
    simpa only [mul_one] using ((hv.mul_left (X * Y - Y * X)).scale n)
  have h₂ := (cong_sub (hu.mul_right Y) (hu.mul_left Y)).mul_right v
  have hleft : ((1 + n • X) * Y - Y * (1 + n • X)) * v =
      n • ((X * Y - Y * X) * v) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      add_sub_add_left_eq_sub, ← smul_sub, smul_mul_assoc]
  have hright : (u * Y - Y * u) * v = u * Y * v - Y := by
    rw [sub_mul, mul_assoc Y u v, huv, mul_one]
  rw [hleft, hright] at h₂
  exact h₁.trans h₂

/-- The integral logarithms of `ρ` defined by the normalized power congruences. -/
def logLimits (p : ℕ) (ρ : Γ →* R) : Set R :=
  {L | ∃ g, Cong (p ^ 2) 1 (ρ g) ∧ ∀ k : ℕ,
    Cong (p ^ (2*k+1)) (1 + p ^ k • L) (ρ g ^ (p ^ k))}

/-- Conjugating a logarithm conjugates all of its normalized power approximants. -/
theorem conj_mem_logLimits {p : ℕ} (ρ : Γ →* R) {Y : R}
    (hY : Y ∈ logLimits p ρ) (a : Γ) : ρ a * Y * ρ a⁻¹ ∈ logLimits p ρ := by
  obtain ⟨g, hg, hY⟩ := hY
  have h1 : ρ a * 1 * ρ a⁻¹ = 1 := by rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  let e := MulAut.conj a
  have he (x : Γ) : ρ (e x) = ρ a * ρ x * ρ a⁻¹ := by
    simp only [e, MulAut.conj_apply, map_mul]
  refine ⟨e g, ?_, ?_⟩
  · rw [he]
    simpa only [h1] using (hg.mul_left (ρ a)).mul_right (ρ a⁻¹)
  · intro k
    rw [← map_pow, ← map_pow e, he, map_pow]
    simpa only [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, h1]
      using ((hY k).mul_left (ρ a)).mul_right (ρ a⁻¹)

end Ring

open Module

section Rational

variable {p : ℕ} [Fact p.Prime] {R Γ : Type*} [Ring R] [Algebra ℤ_[p] R]
  [Module.Finite ℤ_[p] R] [Group Γ] (ρ : Γ →* R)
  {S : Type*} [Ring S] [Algebra ℚ_[p] S] [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] ℚ_[p] S]
  (φ : R →ₐ[ℤ_[p]] S)

/-- The rational span of all integral logarithms contains the brackets of its generators. -/
theorem mul_sub_mul_mem_logSpan {X Y : R} (hX : X ∈ logLimits p ρ) (hY : Y ∈ logLimits p ρ) :
    φ X * φ Y - φ Y * φ X ∈ Submodule.span ℚ_[p] (φ '' logLimits p ρ) := by
  let W := Submodule.span ℚ_[p] (φ '' logLimits p ρ)
  have hY' : φ Y ∈ W := Submodule.subset_span ⟨Y, hY, rfl⟩
  obtain ⟨γ, _, hX⟩ := hX
  apply mem_submodule_of_padic_approx φ.toLinearMap W
  intro k
  let n := p ^ k
  let a := γ ^ n
  have ha : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hC : Cong (n * n) (1 + n • X) (ρ a) := by
    have h := (hX k).mono (pow_dvd_pow p (show k + k ≤ 2*k+1 by omega))
    simpa only [n, a, pow_add, map_pow] using h
  obtain ⟨z, hz⟩ := cong_conj_sub (Y := Y) ha hC
  have hw : φ (ρ a * Y * ρ a⁻¹ - Y) ∈ W := by
    rw [map_sub]
    exact W.sub_mem (Submodule.subset_span ⟨_, conj_mem_logLimits ρ hY a, rfl⟩) hY'
  have hne : (n : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
  refine ⟨-z, (Submodule.smul_mem_iff W hne).mp ?_⟩
  change (n : ℚ_[p]) • (φ X * φ Y - φ Y * φ X - n • φ (-z)) ∈ W
  rw [Nat.cast_smul_eq_nsmul]
  convert hw using 1
  rw [hz, map_add, map_nsmul, map_nsmul, map_sub, map_mul, map_mul, map_neg, smul_neg,
    sub_neg_eq_add, smul_add, smul_smul]

end Rational

end SectionConjecture.Standard.CompactRoots
