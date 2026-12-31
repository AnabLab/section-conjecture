import SectionConjecture.LogBound.Coding.PhysicalLiftNorm
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagNormBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions

/-!
# Comparing the split flag with the first flag at depth

Fxgrid 73–75, pojunction 178–179 and the addendum after (E4).
For each prescribed multiple of the height in the comparison, one
additional unit in the monomial exponent pays for the code size,
the lift and the full change of coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open Filter Real MvPolynomial Coding.OutputJets
open OAI.NumberTheory.Transcendence PadicSchanuel Polylogarithm PolyAction
open scoped Classical MvPolynomialNorm

private theorem weight_norm {s : Shape} {c : s.Code} {J : ℝ} (h : s.CodeBounds c J)
    (o : s.O) (i : s.In) : ‖c o i‖ ≤ J ^ 2 := by
  have card : ((c o i).support.card : ℝ) ≤ J :=
    (Nat.cast_le.mpr (Finset.card_le_card (s.support_subset c o i))).trans h.size
  rw [MvPolynomial.norm_eq_sum, sq]
  calc
    _ ≤ ∑ _a ∈ (c o i).support, J := by
      exact Finset.sum_le_sum fun a _ => by simpa only [Int.norm_eq_abs] using h.weights o i a
    _ ≤ J * J := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card ((Nat.cast_nonneg _).trans card)

private theorem eventually_deep_cost (N C R n : ℕ) :
    ∀ᶠ k : ℝ in atTop, (k ^ 6) ^ N * ((k ^ C) ^ 2 *
      physicalTailCost R (n * k ^ C)) ≤ exp k := by
  let A : ℝ := R * ((R - 1).factorial * 2)
  let e := 6 * N + (C * 2 + (1 + (C + 1) * R))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (1 + (n : ℝ)),
    (Real.isLittleO_pow_exp_atTop (n := e)).def one_pos] with k ha hn bound
  have one : 1 ≤ k := by linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
  have pos : 0 < k := zero_lt_one.trans_le one
  have power : 1 + n * k ^ C ≤ k ^ (C + 1) := by
    calc
      _ ≤ (1 + (n : ℝ)) * k ^ C := by
        rw [add_mul, one_mul]
        exact add_le_add_left (one_le_pow₀ one) _
      _ ≤ k * k ^ C := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := (pow_succ' _ _).symm
  have poly : k ^ e ≤ exp k := by
    simpa only [Real.norm_of_nonneg (pow_nonneg pos.le e),
      Real.norm_of_nonneg (exp_pos k).le, one_mul] using bound
  refine le_trans ?_ poly
  dsimp only [e]
  rw [pow_add, pow_add _ (C * 2), pow_add _ 1, pow_one, pow_mul, pow_mul, pow_mul]
  unfold physicalTailCost
  gcongr

/-- Small monomials at a deep point put the entire first flag within
the prescribed precision of the split flag. All thresholds are
uniform over the codes and the choice of ramp coordinate. -/
theorem eventually_deep_flags (s : Shape) (C : ℕ) (L : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ (D : ℕ) (_ : s.Q) {c : s.Code} {Y : s.Q → ℂ},
      s.CodeBounds c (k ^ C) →
      (∀ q, ‖Y q‖ ≤ L * k ^ 4) →
      (∀ a ∈ s.support c, ‖spin (dot a Y)‖ ≤ exp (-((D + 1 : ℝ) * k))) →
      (∀ a ∈ s.support c, ‖spin (dot a Y)‖ ≤ 1 / 2) ∧
        s.Close (D * k) (s.flag 0 Y) (s.flag c Y) := by
  obtain ⟨N, lip⟩ := s.lip_model
  have cost : ∀ᶠ k : ℝ in atTop, ∀ i : s.In, (k ^ 6) ^ N * ((k ^ C) ^ 2 *
      physicalTailCost (s.level i) (Fintype.card s.Q * k ^ C)) ≤ exp k :=
    eventually_all.mpr fun i => eventually_deep_cost N C _ _
  filter_upwards [cost, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop L]
    with k price hk hL D j c Y code size small
  have one : 1 ≤ k := by linarith only [hk]
  have pos := zero_lt_one.trans_le one
  let δ := exp (-((D + 1 : ℝ) * k))
  have half : δ ≤ 1 / 2 := by
    unfold δ
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le zero_lt_two (hk.trans ?_)
    exact (le_mul_of_one_le_left pos.le (by simp)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨fun a ha => (small a ha).trans half, ?_⟩
  have two : 2 ≤ k ^ 6 := hk.trans (le_self_pow₀ one (by decide))
  have height : ‖Y‖ ≤ k ^ 6 := by
    refine (pi_norm_le_iff_of_nonneg (zero_le_two.trans two)).mpr fun q => (size q).trans ?_
    calc
      L * k ^ 4 ≤ k * k ^ 4 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = k ^ 5 := by ring
      _ ≤ k ^ 6 := pow_le_pow_right₀ one (by decide)
  have errors : ∀ o i m, dist (coeff m (s.lifts 0 Y o i)) (coeff m (s.lifts c Y o i)) ≤
      exp (-(D * k)) / (k ^ 6) ^ N := by
    intro o i m
    rw [Shape.lifts_zero, show coeff m ((0 : s.Lifts ℂ) o i) = 0 from rfl, dist_zero_left]
    have sub := s.support_subset c o i
    have deg := fun a (ha : a ∈ (c o i).support) => degree_le_card_mul (code.letters a (sub ha))
    have ev := physicalLift_small j (s.level i) (c o i) Y (by positivity) (exp_pos _).le
      half deg (fun a ha => by rw [← spin_dot]; exact small a (sub ha))
    refine (norm_coeff_le ..).trans (ev.trans ?_)
    rw [le_div_iff₀' (by positivity)]
    calc
      _ ≤ (k ^ 6) ^ N * ((k ^ C) ^ 2 *
          (physicalTailCost (s.level i) (Fintype.card s.Q * k ^ C) * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (weight_norm code o i)
          (by unfold physicalTailCost; positivity)
      _ ≤ exp k * δ := by
        rw [← mul_assoc ((k ^ C) ^ 2), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (price i) (exp_pos _).le
      _ = _ := by unfold δ; rw [← exp_add]; congr 1; ring
  intro i j
  exact (lip _ two (by positivity) height errors i j).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end SectionConjecture.LogBound.PriceChange
