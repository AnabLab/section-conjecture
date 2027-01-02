import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Lifting coprimality when the first polynomial keeps its degree

Specialization can decrease the degree of the second polynomial. At the
original Sylvester matrix size the resultant then gains a power of the
leading coefficient of the first polynomial, which is still nonzero.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {A k K : Type*} [CommRing A] [Field k] [Field K]

/-- Nonvanishing of the specialized resultant at the original degrees. -/
theorem map_resultant_ne_zero_of_isCoprime (φ : A →+* k) {P B : A[X]}
    (hdeg : (P.map φ).natDegree = P.natDegree) (hP : P.map φ ≠ 0)
    (hcop : IsCoprime (P.map φ) (B.map φ)) :
    φ (resultant P B P.natDegree B.natDegree) ≠ 0 := by
  have hB : (B.map φ).natDegree ≤ B.natDegree := natDegree_map_le
  rw [← resultant_map_map, ← hdeg, ← Nat.add_sub_of_le hB,
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hP))
    (resultant_ne_zero _ _ hcop)

/-- Coprimality after specialization implies coprimality after any injective
map into a field, provided the first polynomial retains its degree and is
nonzero after specialization. -/
theorem isCoprime_map_of_isCoprime_map (φ : A →+* k) (ψ : A →+* K)
    (hψ : Function.Injective ψ) {P B : A[X]}
    (hdeg : (P.map φ).natDegree = P.natDegree) (hP : P.map φ ≠ 0)
    (hcop : IsCoprime (P.map φ) (B.map φ)) :
    IsCoprime (P.map ψ) (B.map ψ) := by
  have hres : resultant P B P.natDegree B.natDegree ≠ 0 := by
    intro h
    apply map_resultant_ne_zero_of_isCoprime φ hdeg hP hcop
    rw [h, _root_.map_zero]
  have hresψ : resultant (P.map ψ) (B.map ψ) ≠ 0 := by
    rw [natDegree_map_eq_of_injective hψ P, natDegree_map_eq_of_injective hψ B,
      resultant_map_map]
    exact (_root_.map_ne_zero_iff ψ hψ).mpr hres
  have hPψ : P.map ψ ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff hψ).mpr
    intro h
    exact hP (by rw [h, Polynomial.map_zero])
  by_contra h
  exact hresψ (resultant_eq_zero_iff.mpr ⟨Or.inl hPψ, h⟩)

end SectionConjecture.Phase2.OuterNorm
