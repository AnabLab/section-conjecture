import SectionConjecture.LogBound.TorusExpansion.SampleTime
import SectionConjecture.LogBound.TorusLevels.BeltIssue

/-!
# One depth for the scalar table and both endpoint estimates

Use the upper end of the cusp interval for the two uniform endpoint
estimates. The resulting error pays for the actual pitch of each
issued label. Neither the cutoff nor the error coefficient needs to
be chosen again after the mesh orders or the phases are given.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

open Filter TorusExpansion Scales
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux

/-- The physical time enters the chosen disc, the moving coefficient
fits the packed comparison, and the extra three units required by the
endpoint estimates fit on both the shared and the correction axes. -/
theorem eventually_belt_sample_depth (B : Band) (c : ℕ) (M : ℝ)
    {charge radius : ℝ} (hc : 0 < charge) (hr : 0 < radius) :
    ∀ᶠ k : ℝ in atTop, ∀ {a s : ℝ}, B.admits a s →
    ∀ {Δ : Type} {o n r : ℕ} (q : BeltAxes Δ o n r a charge),
      (∃ b ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M, q.dep.Sm.val = b * k) →
      M + 4 ≤ q.dep.delta.val → M + 4 ≤ q.dep.error.val →
      let D := q.dep.Sm.val / k
      let Z := q.dep.arc (Δ := Δ) k s
      1 ≤ k ∧ 1 ≤ D ∧ D ≤ k ^ B.τ₁ ∧ 0 ≤ M + 1 ∧
      Real.exp (-((M + 1) * k)) ≤ Real.exp (-(D * k + k)) ∧
      (∀ j : Δ, ((M + 1) + 3) * k ≤ q.dep.common k s (perturb j) ∧
        ((M + 1) + 3) * k ≤ Z (shared (perturb j)) ∧
        ((M + 1) + 3) * k ≤ Z (err j)) ∧
      ∀ (e : Arc Δ → ℕ+) (ξ : Arc Δ → Circle),
        (tint e Z ξ time ^ (e time : ℕ) ≠ 0 ∧ ‖tint e Z ξ time ^ (e time : ℕ)‖ < radius) ∧
        ∀ j, ‖tint e Z ξ (err j) ^ (e (err j) : ℕ)‖ ≤ Real.exp (-((M + 2) * k)) := by
  have hτ : 0 < B.τ₁ := by
    have := B.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hτ).eventually_ge_atTop M,
    eventually_tint_time B hc hr] with k hk grow small
  intro a s adm Δ o n r q cusp delta error D Z
  obtain ⟨b, ⟨lo, hi⟩, eq⟩ := cusp
  have pos : 0 < k := zero_lt_one.trans_le hk
  have ident : D = b := by
    unfold D
    rw [eq, mul_div_cancel_right₀ _ pos.ne']
  have low : 1 ≤ b := by
    push_cast at lo
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have fit : D * k + k ≤ (M + 1) * k := by
    rw [ident, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hi pos.le) le_rfl
  refine ⟨hk, low.trans_eq ident.symm, ident.le.trans (hi.trans grow), by linarith,
    Real.exp_le_exp.mpr (neg_le_neg fit), ?_, ?_⟩
  · intro j
    have hδ := mul_le_mul_of_nonneg_right
      (show (M + 1) + 3 ≤ q.dep.delta.val by linarith only [delta]) pos.le
    have he := mul_le_mul_of_nonneg_right
      (show (M + 1) + 3 ≤ q.dep.error.val by linarith only [error]) pos.le
    exact ⟨hδ, hδ, he⟩
  · intro e ξ
    refine ⟨small adm e Z ξ time ?_, ?_⟩
    · change charge * k ^ a ≤ q.dep.time.val * k ^ q.dep.a
      rw [q.time, q.exponent]
    · intro j
      rw [norm_tint_time]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (show M + 2 ≤ q.dep.error.val by linarith only [error]) pos.le))

end SectionConjecture.LogBound.PriceChange.RoleSlots
