import Mathlib.Algebra.Polynomial.Taylor
import SectionConjecture.Phase2.NodeAnnulusPoints

/-!
# An outer slope from the first two coefficients

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026),
consider functions `P(z) + t B(z)`. On the outer half of the chosen annulus,
`|z - η| ≤ |t|`. Thus bounds on the constant and linear terms at `η` and
integrality of the other Taylor coefficients suffice for the slope calculation.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {W V : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ}

private theorem parameter_bound (D : IsCyclicCover W t z α η ℓ)
    (hV : V ∈ annulus W t z α η)
    (hi : V.valuation (algebraMap K L α) < V.valuation t ^ 2) :
    V.valuation (z - algebraMap K L η) ≤ V.valuation t := by
  have hℓ : V.valuation (ℓ : L) = 1 := by
    simpa using (hV.2.1.isEquiv.eq_one_iff_eq_one (x := (ℓ : K))).mpr
      (by simpa using D.valuation_prime)
  have hη : algebraMap K L η ≠ 0 := (_root_.map_ne_zero _).mpr D.root_ne_zero
  have hdiv : V.valuation (z * (algebraMap K L η)⁻¹ - 1) =
      V.valuation (z - algebraMap K L η) := by
    rw [show z * (algebraMap K L η)⁻¹ - 1 = (z - algebraMap K L η) *
        (algebraMap K L η)⁻¹ by rw [sub_mul, mul_inv_cancel₀ hη],
      map_mul, map_inv₀, D.valuation_root V D.root, inv_one, mul_one]
  rw [← hdiv, sub_one_le_of_pow hℓ (by rw [hdiv]; exact hV.2.2.2.2), mul_pow, inv_pow,
    ← map_pow, D.root, map_neg, map_one, show z ^ ℓ * (-1)⁻¹ - 1 = -(z ^ ℓ + 1) by ring,
    V.valuation.map_neg]
  refine (D.valuation_pow_add_one_le hV.2.2.1).trans (max_le le_rfl ?_)
  rw [map_div₀, div_le_iff₀ (V.valuation.pos_iff.mpr D.transcendental.ne_zero), ← sq]
  exact hi.le

private theorem taylor_at (P : K[X]) (η : K) (z : L) :
    aeval (z - algebraMap K L η) (taylor η P) = aeval z P := by
  rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel]

/-- Conditions on the integral Taylor expansions at the root labelling the
branch. They give the leading term `t B(η)` on its outer half. -/
structure OuterExpansion (W : ValuationSubring L) (α η : K) (P B : K[X]) : Prop where
  small : W.valuation (algebraMap K L (P.eval η)) ^ 2 ≤ W.valuation (algebraMap K L α)
  linear : W.valuation (algebraMap K L (P.derivative.eval η)) < 1
  unit : W.valuation (algebraMap K L (B.eval η)) = 1
  integralP : ∀ n, W.valuation (algebraMap K L ((taylor η P).coeff n)) ≤ 1
  integralB : ∀ n, W.valuation (algebraMap K L ((taylor η B).coeff n)) ≤ 1

variable {P B : K[X]}

private theorem OuterExpansion.first_lt (h : OuterExpansion W α η P B)
    (D : IsCyclicCover W t z α η ℓ) (hV : V ∈ annulus W t z α η)
    (hi : V.valuation (algebraMap K L α) < V.valuation t ^ 2) :
    V.valuation (aeval z P) < V.valuation t := by
  have ht := V.valuation.pos_iff.mpr D.transcendental.ne_zero
  have hz := parameter_bound D hV hi
  rw [← taylor_at P η z, aeval_eq_sum_range]
  refine V.valuation.map_sum_lt ht.ne' fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  rcases i with _ | _ | i
  · rw [pow_zero, mul_one, taylor_coeff_zero]
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    refine lt_of_le_of_lt ?_ hi
    rw [← map_pow, ← map_pow]
    exact (hV.2.1.isEquiv.le_iff_le (x := P.eval η ^ 2) (y := α)).mpr (by simpa using h.small)
  · rw [pow_one, taylor_coeff_one]
    have hl := (hV.2.1.isEquiv.lt_one_iff_lt_one (x := P.derivative.eval η)).mpr h.linear
    exact (mul_le_mul_right hz _).trans_lt (by simpa using mul_lt_mul_of_pos_right hl ht)
  · have hc := (hV.2.1.isEquiv.le_one_iff_le_one (x := (taylor η P).coeff (i + 2))).mpr
      (h.integralP _)
    refine (mul_le_of_le_one_left zero_le hc).trans_lt ?_
    refine (pow_le_pow_left₀ zero_le hz _).trans_lt ?_
    rw [pow_succ]
    exact (mul_lt_of_lt_one_left ht (pow_lt_one₀ zero_le hV.2.2.2.1 (Nat.succ_ne_zero _)))

private theorem OuterExpansion.second_eq (h : OuterExpansion W α η P B)
    (hV : V ∈ annulus W t z α η) : V.valuation (aeval z B) = 1 := by
  have h0 : V.valuation (algebraMap K L (B.eval η)) = 1 :=
    (hV.2.1.isEquiv.eq_one_iff_eq_one (x := B.eval η)).mpr h.unit
  rw [← taylor_at B η z, aeval_eq_sum_range]
  rw [V.valuation.map_sum_eq_of_lt (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [Algebra.smul_def, pow_zero, mul_one, taylor_coeff_zero, h0]
  intro i hi
  have hi0 : i ≠ 0 := by simpa using (Finset.mem_sdiff.mp hi).2
  rw [Algebra.smul_def, Algebra.smul_def, pow_zero, mul_one, taylor_coeff_zero, h0,
    map_mul, map_pow]
  have hc := (hV.2.1.isEquiv.le_one_iff_le_one (x := (taylor η B).coeff i)).mpr (h.integralB i)
  exact (mul_le_of_le_one_left zero_le hc).trans_lt (pow_lt_one₀ zero_le hV.2.2.2.2 hi0)

/-- The expansion gives the slope-one value wherever `|α| < |t|²` on this
branch (§5, `prop:arbitrary-roots`). -/
theorem OuterExpansion.value (h : OuterExpansion W α η P B)
    (D : IsCyclicCover W t z α η ℓ) (hV : V ∈ annulus W t z α η)
    (hi : V.valuation (algebraMap K L α) < V.valuation t ^ 2) :
    V.valuation (aeval z P + t * aeval z B) = V.valuation t := by
  have he : V.valuation (t * aeval z B) = V.valuation t := by
    rw [map_mul, h.second_eq hV, mul_one]
  exact (V.valuation.map_add_eq_of_lt_right ((h.first_lt D hV hi).trans_eq he.symm)).trans he

end SectionConjecture.Phase2.NodeAnnulus
