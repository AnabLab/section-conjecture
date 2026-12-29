import SectionConjecture.LogBound.MovingGates.ChartArc

/-!
# The degree cutoff at the selected time

Trperiod 936–941. Only the nonconstant coefficients enter the
error. At the chosen place each is integral, even for coordinates
whose constant term required a clearing denominator.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

namespace Jet.Constant

variable {θ : qbar} {v : Emb qbar} {b : ℕ} {f : PowerSeries qbar} {z : completedAt v.base}

/-- The error after keeping degrees through n at the selected embedding. -/
theorem tail (h : Constant θ v.cHom b f z) (hv : v.base ≠ none) (hb : 0 < b)
    (ht : v.abv θ < 1) (hf : ∀ i : ℕ, 0 < i → v.abv (PowerSeries.coeff i f) ≤ 1) (n : ℕ) :
    ‖z - v.cHom (partialSum θ f 0 (n + 1))‖ ≤ v.abv θ ^ (n + 1) := by
  let S := fun m => v.cHom (partialSum θ f 0 m)
  have hs : Tendsto S atTop (𝓝 z) := by
    have h0 := (h 0 hb).1.tendsto_sum_nat
    simpa only [S, partialSum, map_sum, piece, ite_true] using h0
  refine le_of_tendsto ((hs.sub_const (S (n + 1))).norm) ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  change ‖S m - S (n + 1)‖ ≤ _
  unfold S
  rw [← map_sub, v.norm_cHom]
  induction m, hm using Nat.le_induction with
  | base => simp [pow_nonneg (v.abv.nonneg θ)]
  | succ m hm ih =>
    rw [partialSum, Finset.sum_range_succ, add_sub_right_comm]
    refine (v.isNonarchimedean hv ..).trans (max_le ih ?_)
    rw [map_mul, term, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, map_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _) (hf m (by omega))).trans
      (pow_le_pow_of_le_one (v.abv.nonneg _) ht.le hm)

end Jet.Constant

namespace Ground.Rule

variable {S J F : Type} [Field F] [Fintype J] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  {a : ℕ} {A L : ℝ} (w : S → ℕ) (c : ℕ) (P : Chart φ S J a A L)
  (y : J → Small φ v U.t b)

theorem arc_unit (i : S) (n : ℕ) (hn : 0 < n) :
    v.abv (PowerSeries.coeff n (PowerSeries.map φ (U.arc w c P y i))) ≤ 1 := by
  rw [arc, coordinate_map, map_add, PowerSeries.coeff_C, ite_eq_right (by omega), zero_add]
  have hi := clears_integrated _ (φ ∘ U.d) (U.digits ∘ y) p c
    (lifted_integral φ (w i) (P.integral i)) U.integral n
  have h := (Emb.isIntegral_iff _).mp hi v (by simp [U.place])
  rwa [map_mul, map_pow, Jet.multiplier_unit U.place, one_pow, one_mul] at h

/-- The same bound holds for each entry of the actual scalar tuple. -/
theorem arc_tail {z : S → completedAt v.base} (h : U.Values w c P y z) (hb : 0 < b)
    (i : S) (n : ℕ) :
    ‖z i - (v.cHom.comp φ) (∑ j ∈ range (n + 1), U.t ^ j *
      PowerSeries.coeff j (U.arc w c P y i))‖ ≤ v.abv (φ U.t) ^ (n + 1) := by
  have ht := (U.arc_jet w c P y h i).tail (by simp [U.place]) hb U.lt
    (U.arc_unit w c P y i) n
  simpa only [Jet.partialSum, Jet.term, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    PowerSeries.coeff_map, RingHom.comp_apply, map_sum, map_mul, map_pow] using ht

end Ground.Rule
end
end SectionConjecture.LogBound.MovingGates.Radial
