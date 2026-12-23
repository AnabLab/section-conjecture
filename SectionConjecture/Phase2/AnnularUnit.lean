import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Roots of principal annular units

The root step of `lem:annular-unit` in §4 of *The p-adic section conjecture*.
Once the annular factorization is given, a root of the monomial factor
extends to a root of the unit.
-/

namespace SectionConjecture.Phase2

open Finset IsUltrametricDist Metric
open scoped NNReal

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]

private theorem norm_mul_sub_one_le {r : ℝ} (hr : r ≤ 1) {x y : A}
    (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) : ‖x * y - 1‖ ≤ r := by
  have hy₁ : ‖y‖ ≤ 1 := by
    rw [← sub_add_cancel y 1]
    exact (norm_add_le_max _ _).trans (max_le (hy.trans hr) norm_one.le)
  have hmul : ‖(x - 1) * y‖ ≤ r :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy₁).trans hx)
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  exact (norm_add_le_max _ _).trans (max_le hmul hy)

private theorem norm_pow_sub_one_le {r : ℝ} (hr : r ≤ 1) {x : A}
    (hx : ‖x - 1‖ ≤ r) (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
  induction n with
  | zero => simpa only [pow_zero, sub_self, norm_zero] using (norm_nonneg _).trans hx
  | succ n ih =>
    rw [pow_succ]
    exact norm_mul_sub_one_le hr ih hx

variable [CompleteSpace A]

/-- In a complete ultrametric ring, a principal unit has an `ℓ`-th root
in the same closed ball about one when `ℓ` has an inverse of norm at most one. -/
theorem exists_unit_pow_eq_of_norm_sub_one_lt_one (ℓ : ℕ) (hℓ : 0 < ℓ) {d u : A}
    (hd : (ℓ : A) * d = 1) (hdnorm : ‖d‖ ≤ 1) (hu : ‖u - 1‖ < 1) :
    ∃ z : Aˣ, (z : A) ^ ℓ = u ∧ ‖(z : A) - 1‖ ≤ ‖u - 1‖ := by
  let r := ‖u - 1‖
  have hr : 0 ≤ r := norm_nonneg _
  let S := closedBall (1 : A) r
  have hOne : (1 : A) ∈ S := mem_closedBall_self hr
  have hnear {x : A} (hx : x ∈ S) : ‖x - 1‖ ≤ r := by
    simpa only [dist_eq_norm] using mem_closedBall.mp hx
  let G (x y : A) := 1 - d * ∑ i ∈ range ℓ, x ^ i * y ^ (ℓ - 1 - i)
  have hSmall {x y : A} (hx : x ∈ S) (hy : y ∈ S) : ‖G x y‖ ≤ r := by
    have hcoef : d * ∑ _i ∈ range ℓ, (1 : A) = 1 := by
      simp only [sum_const, card_range, nsmul_one, mul_comm d]
      exact hd
    have he : G x y = d * ∑ i ∈ range ℓ, ((1 : A) - x ^ i * y ^ (ℓ - 1 - i)) := by
      rw [sum_sub_distrib, mul_sub, hcoef]
    have hsum : ‖∑ i ∈ range ℓ, ((1 : A) - x ^ i * y ^ (ℓ - 1 - i))‖ ≤ r := by
      have hna := IsUltrametricDist.isNonarchimedean_norm (R := A)
      obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty
        (fun i ↦ (1 : A) - x ^ i * y ^ (ℓ - 1 - i)) ⟨0, Finset.mem_range.mpr hℓ⟩
      refine hi.trans ?_
      rw [norm_sub_rev]
      exact norm_mul_sub_one_le hu.le
        (norm_pow_sub_one_le hu.le (hnear hx) i)
        (norm_pow_sub_one_le hu.le (hnear hy) (ℓ - 1 - i))
    rw [he]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hdnorm).trans hsum)
  let f (x : A) := x + d * (u - x ^ ℓ)
  have hLip {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
      ‖f x - f y‖ ≤ r * ‖x - y‖ := by
    have he : f x - f y = G x y * (x - y) := by
      dsimp [f, G]
      rw [sub_mul, one_mul, mul_assoc, geom_sum₂_mul]
      ring
    rw [he]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hSmall hx hy) (norm_nonneg _))
  have hf1 : ‖f 1 - 1‖ ≤ r := by
    have he : f 1 - 1 = d * (u - 1) := by simp [f]
    rw [he]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hdnorm)
  have hf : Set.MapsTo f S S := by
    intro x hx
    change dist (f x) 1 ≤ r
    rw [dist_eq_norm, ← sub_add_sub_cancel (f x) (f 1) 1]
    refine (norm_add_le_max _ _).trans (max_le ?_ hf1)
    exact (hLip hx hOne).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.le).trans (hnear hx))
  let ρ : ℝ≥0 := ⟨r, hr⟩
  have hcon : ContractingWith ρ (hf.restrict f S S) := by
    refine ⟨hu, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ r * dist x.val y.val
    simpa only [dist_eq_norm] using hLip x.property y.property
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hf hcon hOne (edist_ne_top _ _)
  have hz : d * (u - x ^ ℓ) = 0 := by
    have he : x + d * (u - x ^ ℓ) = x := hfix.eq
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hp : x ^ ℓ = u := by
    have he := congrArg (fun z : A ↦ (ℓ : A) * z) hz
    rw [← mul_assoc, hd, one_mul, mul_zero] at he
    exact (sub_eq_zero.mp he).symm
  have huₓ : IsUnit x := by
    have hn : ‖1 - x‖ < 1 := by
      rw [norm_sub_rev]
      exact (hnear hx).trans_lt hu
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hn
  obtain ⟨z, hz⟩ := huₓ
  exact ⟨z, hz.symm ▸ hp, hz.symm ▸ hnear hx⟩

/-- A factorization into a constant, an integral power of an invertible coordinate
and a principal unit gives a root whenever the constant and coordinate have roots.
The exponent may be negative, as in `lem:annular-unit`. -/
theorem exists_pow_eq_annular_factorization (ℓ : ℕ) (hℓ : 0 < ℓ) {d c u : A}
    (hd : (ℓ : A) * d = 1) (hdnorm : ‖d‖ ≤ 1) (hu : ‖u - 1‖ < 1)
    (S : Aˣ) (m : ℤ) (hc : ∃ a : A, a ^ ℓ = c) (hS : ∃ T : Aˣ, T ^ ℓ = S) :
    ∃ z : A, z ^ ℓ = c * ((S ^ m : Aˣ) : A) * u := by
  obtain ⟨a, ha⟩ := hc
  obtain ⟨T, hT⟩ := hS
  obtain ⟨v, hv, -⟩ := exists_unit_pow_eq_of_norm_sub_one_lt_one ℓ hℓ hd hdnorm hu
  have hpow : (T ^ m) ^ ℓ = S ^ m := by
    rw [← zpow_natCast (T ^ m), ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast, hT]
  have hcoe : ((T ^ m : Aˣ) : A) ^ ℓ = ((S ^ m : Aˣ) : A) :=
    congrArg (fun s : Aˣ ↦ (s : A)) hpow
  exact ⟨a * ((T ^ m : Aˣ) : A) * (v : A), by rw [mul_pow, mul_pow, ha, hcoe, hv]⟩

end SectionConjecture.Phase2
