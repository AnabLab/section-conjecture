import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
import SectionConjecture.LogBound.Scales.Range
import SectionConjecture.LogBound.SharedRamp.Principal

/-!
# Time at a complex mark

Trperiod 974–979 and pocode 74–83. Raise the selected root to the
full mesh order to get the time in the Taylor series. At the ramp
the same power is taken in two steps. The estimate is independent
of the angles, labels, mesh orders and admissible exponents.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence VolumeComparison Puiseux

variable {J : Type} (e : J → ℕ+) (S : J → ℝ) (θ : J → Circle) (t : J)

/-- Different mesh orders can read the same physical time. The angle
here is the angle at a root, so it must also be raised to the order. -/
theorem tint_time_eq :
    tint e S θ t ^ (e t : ℕ) =
      (Real.exp (-(S t)) : ℂ) * ((θ t : ℂ) ^ (e t : ℕ)) := by
  rw [tint, mul_pow, ← Complex.ofReal_pow, rad, ← Real.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (by positivity)]

theorem same_tint_time {J' : Type} (e' : J' → ℕ+) (S' : J' → ℝ) (θ' : J' → Circle) (t' : J')
    (hS : S t = S' t') (hθ : (θ t : ℂ) ^ (e t : ℕ) = (θ' t' : ℂ) ^ (e' t' : ℕ)) :
    tint e S θ t ^ (e t : ℕ) = tint e' S' θ' t' ^ (e' t' : ℕ) := by
  rw [tint_time_eq, tint_time_eq, hS, hθ]

theorem norm_tint_time :
    ‖tint e S θ t ^ (e t : ℕ)‖ = Real.exp (-(S t)) := by
  rw [norm_pow, norm_tint, rad, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by positivity)]

theorem tint_time_ne_zero : tint e S θ t ^ (e t : ℕ) ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_eq (norm_tint_time e S θ t).symm)

/-- A single cutoff in the real scale suffices before reading any of
the marked rows. The weights may be chosen at the scale. -/
theorem eventually_tint_time (B : Scales.Band) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ κ : ℝ in atTop, ∀ {a s : ℝ}, B.admits a s →
      ∀ {J : Type} (e : J → ℕ+) (S : J → ℝ) (θ : J → Circle) (t : J),
        c * κ ^ a ≤ S t →
        tint e S θ t ^ (e t : ℕ) ≠ 0 ∧ ‖tint e S θ t ^ (e t : ℕ)‖ < r := by
  have hB : 0 < B.lower := by
    have := B.gamma.1
    unfold Scales.Band.lower Scales.Band.upper
    positivity
  have ht : Tendsto (fun κ : ℝ => c * κ ^ B.lower) atTop atTop :=
    (tendsto_rpow_atTop hB).const_mul_atTop hc
  have hu : Tendsto (fun κ : ℝ => Real.exp (-(c * κ ^ B.lower))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  filter_upwards [eventually_ge_atTop 1, hu.eventually (gt_mem_nhds hr)] with κ hκ hu
  intro a s ha J e S θ t h
  refine ⟨tint_time_ne_zero e S θ t, ?_⟩
  rw [norm_tint_time]
  apply lt_of_le_of_lt _ hu
  exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hκ ha.1.1) hc.le).trans h))

end
end SectionConjecture.LogBound.TorusExpansion

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters Coding.OutputJets Groups ShutterMonomials

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (U : Marking N D g β θ) (hβ : β ≠ 0) (σ : K →+* ℂ)
  {V : FI} (Y : V.α → ℂˣ) (u : ℂˣ)

/-- Both calculations read the zeroth scalar letter. On the arc,
the root at the ramp is the mesh root raised to m, with N m = e. -/
theorem values_time_arc {J : Type} (e : J → ℕ+) (z : J → completedAt none)
    (t : J) (ht : z t ≠ 0) {m : ℕ} (hm : N * m = (e t : ℕ)) :
    (U.values hβ σ Y u (archSlot z t ht m) (.inr 0) : ℂ) = z t ^ (e t : ℕ) := by
  change (((archSlot z t ht m) ^ N : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val]
  change (z t ^ m) ^ N = _
  rw [← pow_mul, Nat.mul_comm m N, hm]

theorem values_time_common (t : ℂˣ) (ht : σ U.time = t) :
    (U.values hβ σ Y u t (.inr 0) : ℂ) = σ θ := by
  change ((t ^ N : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val, ← ht, ← map_pow, U.clock]

end
end SectionConjecture.LogBound.ShutterRoots.Marking
