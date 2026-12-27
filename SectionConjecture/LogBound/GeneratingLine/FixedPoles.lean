import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Excluding the fixed poles of the generating line over the generic coefficient field. -/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

private theorem coprime_of_ne_at_constants {K : Type} [Field K] (f : ℂ →+* K)
    (P : K[X]) (D : ℂ[X]) (hd : D ≠ 0) (fixed : ∀ w : ℂ, P.eval (f w) ≠ 0) :
    IsCoprime P (D.map f) := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits D)
  have h : IsUnit (C (f D.leadingCoeff)) :=
    ((isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hd)).map f).map C
  rw [hm, Polynomial.map_mul, map_C, isCoprime_mul_unit_left_right h]
  clear hm
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.map_one]
    exact isCoprime_one_right
  | cons w m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      map_X, map_C]
    refine IsCoprime.mul_right ?_ ih
    rw [isCoprime_comm, (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact fixed w

/-- A polynomial with no fixed zero over the parameters stays coprime to
every nonzero constant-coefficient denominator in the generic fibre. -/
theorem coprime_of_no_fixed_zero {ι : Type} (Q : (MvPolynomial ι ℂ)[X]) (D : ℂ[X])
    (hd : D ≠ 0) (fixed : ∀ w : ℂ, Q.eval (MvPolynomial.C w) ≠ 0) :
    IsCoprime (Q.map (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))))
      ((D.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)).map
        (algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ)))) := by
  rw [map_map]
  refine coprime_of_ne_at_constants _ _ _ hd fun w => ?_
  rw [RingHom.comp_apply, eval_map_apply]
  exact mt (_root_.map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp (fixed w)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
