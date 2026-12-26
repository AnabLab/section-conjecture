import SectionConjecture.LogBound.MovingGates.ChartArc
import SectionConjecture.LogBound.MovingGates.DeepTail

/-!
# A single corrected tuple for the actual receiver slots

Trperiod 982–1013. The time scaling precedes the height. At every
sufficiently large height choose one tuple for all designated slots,
including zero corrections, for any issued positive root orders.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates.Radial

open Filter Real

/-- The family of arguments of the receiver comparison. The time
and error axes are distinct. All other entries have already been fixed. -/
def CorrectedTupleGoal : Prop :=
  ∀ (p : Nat.Primes) (ρ R₀ L ε δ : ℝ), ρ < 1 → 0 < δ → δ < ε →
  ∃ c₀ : ℕ, ∀ c ≥ c₀, L ≤ c * log p.val ∧
  ∀ᶠ k : ℝ in atTop,
    ∀ {A X F K : Type} [Field F] [NormedField K] [IsAlgClosed K]
      (φ : F →+* K) (arc : X → PowerSeries F)
      (t : A) (err : X ↪ A) (e : A → ℕ+) (z₀ : A → K) (θ : K)
      (y x : X → K) (R : ℝ), R ≤ R₀ → t ∉ Set.range err → ‖θ‖ ≤ ρ →
    let P (i : X) := (PowerSeries.trunc (⌊k ^ 2⌋₊ + 1) (arc i)).eval₂ φ θ
    (∀ i, ‖y i - P i‖ ≤ exp (-(k ^ (1 + ε)))) →
    (∀ i, ‖x i - y i‖ ≤ exp (-(k ^ (1 + ε)))) →
    ∃ z : A → K,
      (∀ j, j ≠ t → j ∉ Set.range err → z j = z₀ j) ∧
      z t ^ (e t : ℕ) = θ ∧
      ‖z t‖ ^ (e t : ℕ) < 1 ∧
      exp (-(c * log p.val)) * (1 - ‖z t‖ ^ (e t : ℕ))⁻¹ ≤ exp (-R) / 2 ∧
      (∀ i, z (err i) ^ (e (err i) : ℕ) = x i - P i) ∧
      (∀ i, ‖z (err i)‖ ^ (e (err i) : ℕ) ≤ exp (-R) / 2) ∧
      (∀ i, ‖z (err i)‖ ^ (e (err i) : ℕ) ≤ exp (-(k ^ (1 + δ))))

namespace CorrectedTuple

/-- The scale threshold: a natural number beyond which the time scale meets the lower
requirement `L` and beats the distance of the time from the unit circle. -/
theorem exists_scale (p : Nat.Primes) (ρ R₀ L : ℝ) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, L ≤ c * log p.val ∧
      exp (-(c * log p.val)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2 := by
  have hp : 0 < log (p.val : ℝ) := log_pos (by exact_mod_cast p.prop.one_lt)
  have h : Tendsto (fun c : ℕ => (c : ℝ) * log p.val) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have h' : Tendsto (fun c : ℕ => exp (-(c * log p.val)) * (1 - ρ)⁻¹) atTop (nhds 0) := by
    simpa only [zero_mul, Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp h).mul_const (1 - ρ)⁻¹
  exact eventually_atTop.mp ((h.eventually_ge_atTop L).and
    (h'.eventually_le_const (by positivity)))

/-- The height threshold: twice the larger precision is within the smaller one, which in turn
is within half the receiver radius. -/
theorem eventually_precision (R₀ : ℝ) {ε δ : ℝ} (hδ : 0 < δ) (hε : δ < ε) :
    ∀ᶠ k : ℝ in atTop, 2 * exp (-(k ^ (1 + ε))) ≤ exp (-(k ^ (1 + δ))) ∧
      exp (-(k ^ (1 + δ))) ≤ exp (-R₀) / 2 := by
  have h₂ : (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr hε)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by linarith : 0 < 1 + δ)).eventually_ge_atTop
      (max (log 2) (R₀ + log 2))] with k hk h h'
  have ha := (le_max_left _ _).trans h'
  have hb := (le_max_right _ _).trans h'
  have hm : k ^ (1 + δ) * 2 ≤ k ^ (1 + ε) := by
    rw [show 1 + ε = 1 + δ + (ε - δ) by ring, rpow_add hk (1 + δ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  constructor
  · rw [h₂, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · rw [h₂, ← exp_sub]
    exact exp_le_exp.mpr (by linarith)

/-- Roots of prescribed values at the time slot and at all error slots, with every other entry
preserved. The prescribed values may vanish. -/
theorem exists_roots {A X K : Type} [Field K] [IsAlgClosed K] (t : A) (err : X ↪ A)
    (e : A → ℕ+) (z₀ : A → K) (θ : K) (u : X → K) (ht : t ∉ Set.range err) :
    ∃ z : A → K, (∀ j, j ≠ t → j ∉ Set.range err → z j = z₀ j) ∧
      z t ^ (e t : ℕ) = θ ∧ ∀ i, z (err i) ^ (e (err i) : ℕ) = u i := by
  classical
  choose r hr using fun (j : A) (a : K) => IsAlgClosed.exists_pow_nat_eq a (e j).pos
  refine ⟨Function.extend err (fun i => r (err i) (u i)) (Function.update z₀ t (r t θ)),
    fun j hj hj' => ?_, ?_, fun i => ?_⟩
  · rw [Function.extend_apply' _ _ _ hj', Function.update_of_ne hj]
  · rw [Function.extend_apply' _ _ _ ht, Function.update_self, hr]
  · rw [err.injective.extend_apply, hr]

end CorrectedTuple

/-- **One corrected tuple at a uniform cutoff.** The time and all corrections have simultaneous
roots of the issued orders, which pass the three norm tests of the receiver; the scale threshold
is chosen before the height, and the height threshold before all the varying data. -/
theorem correctedTuple : CorrectedTupleGoal := by
  intro p ρ R₀ L ε δ hρ hδ hε
  obtain ⟨c₀, hc₀⟩ := CorrectedTuple.exists_scale p ρ R₀ L
  refine ⟨c₀, fun c hc => ⟨(hc₀ c hc).1, ?_⟩⟩
  filter_upwards [CorrectedTuple.eventually_precision R₀ hδ hε] with k hk
  intro A X F K _ _ _ φ arc t err e z₀ θ y x R hR ht hθ P hy hx
  obtain ⟨z, hz, hzt, hze⟩ :=
    CorrectedTuple.exists_roots t err e z₀ θ (fun i => x i - P i) ht
  have hnt : ‖z t‖ ^ (e t : ℕ) = ‖θ‖ := by rw [← norm_pow, hzt]
  have hRR : exp (-R₀) / 2 ≤ exp (-R) / 2 := by gcongr
  have herr (i : X) : ‖z (err i)‖ ^ (e (err i) : ℕ) ≤ exp (-(k ^ (1 + δ))) := by
    rw [← norm_pow, hze]
    have := norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (P i)
    linarith [hx i, hy i, hk.1]
  refine ⟨z, hz, hzt, ?_, ?_, hze, fun i => (herr i).trans (hk.2.trans hRR), herr⟩
  · rw [hnt]
    exact hθ.trans_lt hρ
  · rw [hnt]
    refine le_trans ?_ ((hc₀ c hc).2.trans hRR)
    have := sub_pos.mpr hρ
    gcongr

end SectionConjecture.LogBound.MovingGates.Radial
