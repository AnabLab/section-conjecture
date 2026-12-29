import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Finite coefficient tests for the implicit system

Trperiod 779–795. In a product with two centred factors, each
coefficient through degree n+1 uses coefficients of the factors
only through degree n. The coefficient ring can be any subring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries Finset

variable {k J σ : Type} [Field k] (A : Subring k) (n : ℕ)

/-- The coefficients through degree n belong to the given subring. -/
def segment : Subring (MvPowerSeries J k) where
  carrier := {f | ∀ d : J →₀ ℕ, d.degree ≤ n → coeff d f ∈ A}
  zero_mem' := fun d _ => by simp
  one_mem' := by
    classical
    intro d _
    rw [coeff_one]
    split <;> simp
  add_mem' := by
    intro f g hf hg d hd
    rw [map_add]; exact A.add_mem (hf d hd) (hg d hd)
  neg_mem' := by
    intro f hf d hd
    rw [map_neg]; exact A.neg_mem (hf d hd)
  mul_mem' := by
    classical
    intro f g hf hg d hd
    rw [coeff_mul]
    refine A.sum_mem fun e he => ?_
    have h : e.1.degree + e.2.degree ≤ n := by
      rw [← map_add, mem_antidiagonal.mp he]; exact hd
    exact A.mul_mem (hf _ (by omega)) (hg _ (by omega))

variable {A n} {f g : MvPowerSeries J k}

theorem mem_segment_iff :
    f ∈ segment A n ↔ ∀ d : J →₀ ℕ, d.degree ≤ n → coeff d f ∈ A := Iff.rfl

theorem segment_X (i : J) : X i ∈ segment A n := by
  classical
  intro d _
  rw [coeff_X]; split <;> simp

theorem segment_zero (hf : constantCoeff f = 0) : f ∈ segment A 0 := by
  intro d hd
  rw [(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hd), coeff_zero_eq_constantCoeff,
    hf]
  exact A.zero_mem

theorem segment_smul {a : k} (ha : a ∈ A) (hf : f ∈ segment A n) : a • f ∈ segment A n := by
  intro d hd
  rw [coeff_smul]
  exact A.mul_mem ha ((mem_segment_iff.mp hf) d hd)

/-- Scaling a polynomial by the common denominator before evaluation
requires only one copy of that denominator. -/
theorem segment_aeval {y : σ → MvPowerSeries J k} {a : k}
    {p : MvPolynomial σ k} (hp : ∀ d ∈ p.support, a * p.coeff d ∈ A)
    (hy : ∀ i, y i ∈ segment A n) :
    a • MvPolynomial.aeval y p ∈ segment A n := by
  change a • (MvPolynomial.eval₂ C y p) ∈ segment A n
  rw [MvPolynomial.eval₂_eq, smul_sum]
  refine (segment A n).sum_mem fun d hd => ?_
  rw [← MvPowerSeries.smul_eq_C_mul, smul_smul]
  exact segment_smul (hp d hd)
    ((segment A n).prod_mem fun i _ => (segment A n).pow_mem (hy i) _)

/-- A centred pair gains one degree even with an extra series factor. -/
theorem segment_step {h : MvPowerSeries J k} (hh : h ∈ segment A n)
    (hf : f ∈ segment A n) (hg : g ∈ segment A n)
    (hf₀ : constantCoeff f = 0) (hg₀ : constantCoeff g = 0) :
    h * (f * g) ∈ segment A (n + 1) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine A.sum_mem fun e he => ?_
  have h₁ : e.1.degree + e.2.degree ≤ n + 1 := by
    rw [← map_add, mem_antidiagonal.mp he]; exact hd
  by_cases h₂ : e.2.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h₂, coeff_zero_eq_constantCoeff, map_mul, hf₀, zero_mul,
      mul_zero]
    exact A.zero_mem
  refine A.mul_mem ((mem_segment_iff.mp hh) _ (by omega)) ?_
  rw [coeff_mul]
  refine A.sum_mem fun c hc => ?_
  have h₃ : c.1.degree + c.2.degree = e.2.degree := by rw [← map_add, mem_antidiagonal.mp hc]
  by_cases h₄ : c.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h₄, coeff_zero_eq_constantCoeff, hf₀, zero_mul]
    exact A.zero_mem
  by_cases h₅ : c.2.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h₅, coeff_zero_eq_constantCoeff, hg₀, mul_zero]
    exact A.zero_mem
  exact A.mul_mem ((mem_segment_iff.mp hf) _ (by omega)) ((mem_segment_iff.mp hg) _ (by omega))

end
end SectionConjecture.LogBound.InverseChart
