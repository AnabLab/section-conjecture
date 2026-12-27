import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-! Changing coefficient rings while preserving squarefreeness. -/

set_option autoImplicit false

noncomputable section
open Polynomial
open scoped nonZeroDivisors

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {ι : Type}

/-- Swap the variable on the line with the perturbation variables,
keeping the coefficient field unchanged. -/
def flipVariables (ι : Type) : (MvPolynomial ι ℂ)[X] ≃ₐ[ℂ] MvPolynomial ι ℂ[X] :=
  (MvPolynomial.optionEquivLeft ℂ ι).symm.trans (MvPolynomial.optionEquivRight ℂ ι)

/-- A coefficient becomes a polynomial in the perturbation variables. -/
@[simp] theorem flip_C (g : MvPolynomial ι ℂ) :
    flipVariables ι (C g) = MvPolynomial.map C g := by
  induction g using MvPolynomial.induction_on with
  | C z => simp [flipVariables]
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq, _root_.map_add]
  | mul_X p i hp =>
    rw [_root_.map_mul, _root_.map_mul, hp, _root_.map_mul]
    simp [flipVariables]

/-- The line variable goes into the coefficient ring. -/
@[simp] theorem flip_X (ι : Type) :
    flipVariables ι X = MvPolynomial.C X := by
  simp [flipVariables]

private lemma squarefree_localized {R S : Type} [CommRing R] [IsDomain R]
    [DecompositionMonoid R] [CommRing S] [IsDomain S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (hinj : Function.Injective (algebraMap R S))
    {x : R} (hx : Squarefree x) : Squarefree (algebraMap R S x) := by
  apply IsRadical.squarefree (fun he => hx.ne_zero (hinj (he.trans (_root_.map_zero _).symm)))
  apply (isRadical_iff_pow_one_lt 2 one_lt_two).mpr
  rintro y ⟨b, hb⟩
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M y
  obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj M b
  change y * algebraMap R S (s : R) = algebraMap R S a at ha
  change b * algebraMap R S (t : R) = algebraMap R S c at hc
  have hd : x ∣ (a * (t : R)) ^ 2 := by
    refine ⟨c * (t : R) * (s : R) ^ 2, hinj ?_⟩
    simp only [_root_.map_pow, _root_.map_mul, ← ha, ← hc]
    rw [mul_pow, mul_pow, hb]
    ring
  have hm := _root_.map_dvd (algebraMap R S) (hx.isRadical 2 _ hd)
  rw [_root_.map_mul, ← ha, (IsLocalization.map_units S t).dvd_mul_right,
    (IsLocalization.map_units S s).dvd_mul_right] at hm
  exact hm

private lemma squarefree_const {R : Type} [CommRing R] [IsDomain R]
    {x : R} (hx : Squarefree x) : Squarefree (C x) := by
  intro p hp
  have hd := natDegree_le_of_dvd ((dvd_mul_right p p).trans hp) (C_ne_zero.mpr hx.ne_zero)
  rw [natDegree_C] at hd
  have he := eq_C_of_natDegree_le_zero hd
  rw [he] at hp ⊢
  have hm := _root_.map_dvd (evalRingHom (0 : R)) hp
  simp only [_root_.map_mul, coe_evalRingHom, eval_C] at hm
  exact (hx _ hm).map C

attribute [local instance] Polynomial.algebra in
/-- Passing to the fraction field of the perturbation coefficients
preserves squarefreeness. -/
theorem squarefree_fraction {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (q : R[X]) (hs : Squarefree q) :
    Squarefree (q.map (algebraMap R (FractionRing R))) := by
  let _ := Polynomial.isLocalization R⁰ (FractionRing R)
  exact squarefree_localized (S := (FractionRing R)[X]) (R⁰.map C)
    (Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))) hs

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The squarefree complement stays squarefree over the rational function
field of the line. -/
theorem squarefree_mv_fraction (g : MvPolynomial ι ℂ) (hs : Squarefree g) :
    Squarefree (MvPolynomial.map ((algebraMap ℂ[X] (FractionRing ℂ[X])).comp C) g) := by
  have hg : Squarefree (MvPolynomial.map C g) := by
    rw [← flip_C]
    intro y hy
    obtain ⟨p, rfl⟩ := (flipVariables ι).surjective y
    rw [← _root_.map_mul, map_dvd_iff] at hy
    exact (squarefree_const hs _ hy).map _
  rw [← MvPolynomial.map_map]
  exact squarefree_localized (S := MvPolynomial ι (FractionRing ℂ[X]))
    ((ℂ[X])⁰.map MvPolynomial.C)
    (MvPolynomial.map_injective _ (IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]))) hg

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
