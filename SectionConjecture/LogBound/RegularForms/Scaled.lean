import SectionConjecture.LogBound.InverseChart.ArithmeticChart
import SectionConjecture.Foundations.MvPowerSeriesPoincare

/-!
# Integral derivatives after clearing the parameters

Trperiod 779–815. Each derivative is regular. Scaling the inputs
by m² contributes m² outside the derivative, which also clears
the constant term of that regular function.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open InverseChart MvPowerSeries

variable {k J : Type} [Field k]

theorem derivative_scale (a : k) (f : MvPowerSeries J k) (i : J) :
    pderiv i (scale J a f) = a • scale J a (pderiv i f) := by
  ext d
  rw [coeff_pderiv, scale_coeff, map_smul, scale_coeff, coeff_pderiv,
    map_add, Finsupp.degree_single, pow_succ, smul_eq_mul]
  ring

variable {R σ ι : Type} [CharZero k] [CommRing R] [Algebra k R] [Fintype σ]
  {q : R →ₐ[k] k} {u : σ → R} {b : Parameters q u}
  {r : ι × b.J → Regular q} (D : ArithmeticChart b r)
  {f : R →ₐ[k] b.Series} (hf : b.IsInverse f) {y : ι → b.Series}
  (hy : ∀ i, f (r i).den * pderiv i.2 (y i.1) = f (r i).num)
  {F : IntermediateField ℚ k} {m : ℕ}

include hf hy in
theorem derivative_integral (hF : D.ground.field ≤ F) (hm : 0 < m) (hd : D.ground.den ∣ m)
    (i : ι) (j : b.J) (d : b.J →₀ ℕ) :
    coeff d (pderiv j (scale b.J (m ^ 2 : k) (y i))) ∈ integers F := by
  rw [derivative_scale, map_smul, smul_eq_mul]
  have he := hy (i, j)
  by_cases h : d = 0
  · rw [h, coeff_zero_eq_constantCoeff_apply, scale_constant,
      Regular.Formula.constant (r := r (i, j)) hf.origin he, sq, mul_assoc]
    refine (integers F).mul_mem (integers_nat F _) (multiple_mem D.ground hF hd ?_)
    exact Or.inr (Set.mem_iUnion.mpr ⟨(i, j), (D.formula (i, j)).centre_mem⟩)
  have hs := congrArg (scale b.J (m ^ 2 : k)) he
  rw [map_mul] at hs
  have hc := D.coefficients hF hm hd hf (i, j) hs d
  exact (integers F).mul_mem ((integers F).pow_mem (integers_nat F _) _)
    (mem_integers.mpr ⟨hc.1, hc.2 h⟩)

end SectionConjecture.LogBound.RegularForms
