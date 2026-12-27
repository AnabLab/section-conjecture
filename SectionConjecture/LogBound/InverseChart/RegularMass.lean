import SectionConjecture.LogBound.InverseChart.PolynomialMass
import SectionConjecture.LogBound.InverseChart.IntegralValue

/-!
# Absolute sums of the regular functions

Trperiod 779–795. Estimate each of the vanishing functions by
its fixed polynomial coefficients times the bound on the original
coordinates. For the regular value, use that the normalized
denominator differs from one by a centred function.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries Finset

variable {k R σ J : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype σ] [Finite J] {q : R →ₐ[k] k} {u : σ → R} {a : R}
  (v : AbsoluteValue k ℝ) {r δ : ℝ}

namespace Terms

/-- Sum of the absolute values of the polynomial coefficients. -/
def cost (t : Terms q u a) : ℝ := ∑ i, total v (t.P i)

theorem cost_nonneg (t : Terms q u a) : 0 ≤ cost v t :=
  sum_nonneg fun _ _ => total_nonneg v _

theorem mass_le (t : Terms q u a) (hr : 0 ≤ r) (hd : δ ≤ 1)
    {f : R →ₐ[k] MvPowerSeries J k} {n : ℕ}
    (h : ∀ i, mass v r n (f (shift q u i)) ≤ δ) :
    mass v r n (f a) ≤ cost v t * δ := by
  conv_lhs => rw [← t.eqn, map_sum]
  rw [cost, sum_mul]
  refine le_trans (mass_sum v hr _ _ _) (sum_le_sum fun i _ => ?_)
  rw [map_mul, MvPolynomial.comp_aeval_apply]
  exact le_trans (mass_mul v hr _ _ _)
    (mul_le_mul (mass_aeval v hr (fun j => (h j).trans hd) _) (h i)
      (mass_nonneg v hr _ _) (total_nonneg v _))

end Terms

namespace Regular.Formula

variable {l : Regular q} (w : Formula l u)

/-- Joint bound for the centred numerator and the denominator defect. -/
def cost : ℝ := Terms.cost v w.upper + Terms.cost v w.lower

theorem mass_le (hr : 0 ≤ r) (hd : δ ≤ 1) (hc : cost v w * δ ≤ 1)
    {f : R →ₐ[k] MvPowerSeries J k} (hf : ∀ a, constantCoeff (f a) = q a)
    (h : ∀ n i, mass v r n (f (shift q u i)) ≤ δ)
    {y : MvPowerSeries J k} (hy : f l.den * y = f l.num) (n : ℕ) :
    mass v r n (y - C l.centre) ≤ 1 := by
  have hz : constantCoeff (y - C l.centre) = 0 := by
    rw [map_sub, constantCoeff_C, constant hf hy, sub_self]
  have hl₀ : constantCoeff (f l.defect) = 0 := (hf _).trans l.defect_zero
  induction n with
  | zero => rw [mass_zero v hz]; exact zero_le_one
  | succ n ih =>
    refine le_trans ?_ hc
    rw [cost, add_mul, l.relation f hy]
    refine le_trans (mass_add v hr _ _ _) (add_le_add (Terms.mass_le v w.upper hr hd (h _)) ?_)
    have hm := mass_step v hr n 1 hl₀ hz
    rw [one_mul, mass_one, one_mul] at hm
    exact hm.trans ((mul_le_of_le_one_right (mass_nonneg v hr _ _) ih).trans
      (Terms.mass_le v w.lower hr hd (h _)))

end Regular.Formula
end
end SectionConjecture.LogBound.InverseChart
