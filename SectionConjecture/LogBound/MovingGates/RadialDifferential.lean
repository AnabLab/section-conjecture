import SectionConjecture.LogBound.MovingGates.SeriesChart
import SectionConjecture.LogBound.Complexity.Integral
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# From bounds on the differential to the radial coefficients

Trperiod 779–808. Multiplication by the total degree is the
sum of the contributions of the partial derivatives. Thus only
the differential needs an integrality estimate for a logarithm.
For the constants choose one denominator for the whole chart.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Real Finset MvPowerSeries

variable {F J S : Type} [Field F] (φ : F →+* qbar) {L : ℝ}

/-- Uniform coefficients of a regular function or of a primitive. -/
def Bounded (w : ℕ) (f : MvPowerSeries J F) (L : ℝ) : Prop :=
  if w = 0 then
    ∀ (v : Emb qbar) (d : J →₀ ℕ), 0 < d.degree →
      v.abv (φ (MvPowerSeries.coeff d f)) ≤ exp (v.arch (L * d.degree))
  else
    ∀ (v : Emb qbar) (i : J) (d : J →₀ ℕ),
      v.abv (φ (MvPowerSeries.coeff d (pderiv i f))) ≤ exp (v.arch (L * (d.degree + 1)))

variable [Fintype J] {φ} {w : ℕ} {f : MvPowerSeries J F}

theorem Bounded.raw_le (h : Bounded φ w f L) (v : Emb qbar) (d : J →₀ ℕ) (hd : 0 < d.degree) :
    v.abv (φ (raw w d.degree (MvPowerSeries.coeff d f))) ≤
      exp (v.arch (((Fintype.card J : ℝ) + L) * d.degree)) := by
  rw [raw, ite_eq_right hd.ne', add_mul, Emb.arch_add]
  unfold Bounded at h
  split at h <;> rename_i hw
  · rw [ite_eq_left hw]
    exact (h v d hd).trans (exp_le_exp.mpr (le_add_of_nonneg_left (v.arch_nonneg (by positivity))))
  rw [ite_eq_right hw]
  have he : (d.degree : F) * MvPowerSeries.coeff d f = ∑ i, MvPowerSeries.coeff d f * (d i : F) := by
    rw [← mul_sum, Finsupp.degree_eq_sum, Nat.cast_sum, mul_comm]
  rw [he, map_sum]
  refine v.abv_sum_le_of_card ?_ ?_
  · rw [card_univ]
    have ht : (1 : ℝ) ≤ d.degree := by exact_mod_cast hd
    exact (le_mul_of_one_le_right (by positivity) ht).trans
      (by linarith only [Real.add_one_le_exp ((Fintype.card J : ℝ) * d.degree)])
  intro i _
  rcases (d i).eq_zero_or_pos with hi | hi
  · simpa [hi] using (exp_pos (v.arch (L * d.degree))).le
  have h₁ : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have h₂ := congrArg (fun a : J →₀ ℕ => (a.degree : ℝ)) h₁
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at h₂
  have hi' := h v i (d - Finsupp.single i 1)
  rwa [coeff_pderiv, h₁, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hi,
    Nat.cast_one, sub_add_cancel, h₂] at hi'

/-- Assemble the chart, choosing the denominator and offset before
any local target. The original power series are retained literally. -/
theorem exists_expansion [Finite S] {w : S → ℕ} {f : S → MvPowerSeries J F}
    (h : ∀ i, Bounded φ (w i) (f i) L) :
    ∃ (a : ℕ) (A : ℝ), 0 < a ∧ 0 ≤ A ∧
      ∃ D : Expansion φ w J a A (Fintype.card J + L), D.series = f := by
  let z := fun i => φ (MvPowerSeries.coeff 0 (f i))
  obtain ⟨G⟩ := Complexity.Ground.exists_for (Set.finite_range z)
  obtain ⟨B, hB⟩ := (Emb.light_logsAff (Set.finite_range z)).bounded
  refine ⟨G.den, max B 0, G.pos, le_max_right .., ⟨f, fun i => G.integral _
    (Set.mem_range_self i), ?_, ?_, fun i => (h i).raw_le⟩, rfl⟩
  · intro i v hv
    exact (v.abv_le_exp_logsAff (Set.finite_range z) i).trans
      (exp_le_exp.mpr ((le_abs_self _).trans ((hB v).trans (le_max_left ..))))
  · intro i d hd
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, ite_eq_right hv, exp_zero] using (h i).raw_le v d hd

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
