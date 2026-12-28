import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import SectionConjecture.LogBound.GeneratingLine.LineFraction

/-! Excluding repeated factors in the line variable. -/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {ι : Type}

/-- A polynomial in the line variable alone becomes constant in all
perturbation variables. -/
@[simp] lemma flip_map_C (a : ℂ[X]) :
    flipVariables ι (a.map MvPolynomial.C) = MvPolynomial.C a := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, _root_.map_add, ha, hb, _root_.map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

/-- After the variable swap and localization, the only divisors that
can become units depend on the line variable alone. The absence of fixed
roots prevents every such nonconstant divisor. -/
theorem squarefree_of_flip (Q : (MvPolynomial ι ℂ)[X])
    (h : Squarefree (MvPolynomial.map (algebraMap ℂ[X] (FractionRing ℂ[X]))
      (flipVariables ι Q))) (fixed : ∀ w : ℂ, Q.eval (MvPolynomial.C w) ≠ 0) :
    Squarefree Q := by
  intro p hp
  have hd := _root_.map_dvd (MvPolynomial.map (algebraMap ℂ[X] (FractionRing ℂ[X])))
    (_root_.map_dvd (flipVariables ι) hp)
  rw [_root_.map_mul, _root_.map_mul] at hd
  have hu := h _ hd
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
  rw [MvPolynomial.coeff_map, ← MvPolynomial.map_C] at hc
  let a := (flipVariables ι p).coeff 0
  have he : p = a.map MvPolynomial.C := by
    apply (flipVariables ι).injective
    rw [flip_map_C]
    exact MvPolynomial.map_injective _ (IsFractionRing.injective _ _) hc
  have ha : IsUnit a := by
    rw [isUnit_iff_degree_eq_zero]
    by_contra hdeg
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root a hdeg
    obtain ⟨r, hr⟩ := (dvd_mul_right p p).trans hp
    apply fixed w
    rw [hr, he, eval_mul, eval_map_apply, hw, _root_.map_zero, zero_mul]
  rw [he]
  exact ha.map (mapRingHom MvPolynomial.C)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
