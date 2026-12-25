import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Denominator
import OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricProper

/-!
# Good reduction outside a finite set of primes

Item #1029 of the Theorem 5.1 work list (#557), item 11 of the assembly sketch (#719). The
finite set `S` of §5 contains the residue characteristics of the places of bad reduction of `X`.
That there are finitely many is spreading out:
`SmoothProjCurve.exists_finset_hasGoodReduction`.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped NumberField

/-- An element of a field `K` that is integral over `ℤ` lies in every valuation subring `O` of
`K`, because `O` is integrally closed in `K`. In particular `O` contains `𝓞 K`. -/
theorem mem_valuationSubring_of_isIntegral_int {K : Type*} [Field K] (O : ValuationSubring K)
    {x : K} (hx : IsIntegral ℤ x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (hx.tower_top (A := O))
  exact y.2

/-- A finite subset `s` of a number field `K` lies in every valuation subring of `K` whose residue
characteristic is outside a finite set `T`. Take `T` to be the prime factors of a common
denominator `d` of `s`: then `d` is a unit in such a valuation subring, and `d • x` is integral
over `ℤ` for every `x ∈ s`. -/
theorem exists_finset_subset_valuationSubring {K : Type*} [Field K] [NumberField K]
    (s : Finset K) :
    ∃ T : Finset ℕ, ∀ O : ValuationSubring K, ringChar (IsLocalRing.ResidueField O) ∉ T →
      ∀ x ∈ s, x ∈ O := by
  let d : ℕ := ∏ x ∈ s, Algebra.natDenominator x
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)).natDenominator_ne_zero
  refine ⟨d.primeFactors, fun O hO x hx ↦ ?_⟩
  have hunit : IsUnit (d : O) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    intro h
    have hdvd := ringChar.dvd h
    refine hO (Nat.mem_primeFactors.mpr ⟨?_, hdvd, hd0⟩)
    refine (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField O) _).resolve_right fun h0 ↦ ?_
    rw [h0, zero_dvd_iff] at hdvd
    exact hd0 hdvd
  obtain ⟨v, hv⟩ := hunit.exists_left_inv
  have hv' : (v : K) * (d : K) = 1 := by simpa using congrArg (algebraMap O K) hv
  have hdx : (d : K) * x ∈ O := by
    rw [← nsmul_eq_mul]
    exact mem_valuationSubring_of_isIntegral_int O
      (Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ hx))
  rw [show x = (v : K) * ((d : K) * x) by rw [← mul_assoc, hv', one_mul]]
  exact mul_mem v.2 hdx

open OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricProper.Construction
  OAI.ArithmeticGeometry.Models.CoefficientSystem.Constructions.Foundations in
/-- **Standard result.** A smooth projective curve `X` over a number field `K` has good reduction
at all places outside a finite set of residue characteristics: there is a finite set `T` of
natural numbers such that `X` has a smooth proper model over every valuation subring `O` of `K`
whose residue characteristic is not in `T`. This includes `O = K`, with residue characteristic
`0`.

Proof sketch. `X` is of finite presentation over `K`, so it descends to a scheme `𝒳` of finite
presentation over `𝓞_K[1/t]` for some integer `t ≠ 0` (A. Grothendieck, *EGA IV*, 8.8.2).
After enlarging `t`, `𝒳` is proper (8.10.5) and smooth (17.7.8), its fibres are geometrically
connected (*EGA IV₃*, 12.2.4; B. Poonen, *Rational points on varieties*, §3.2 and App. C), and
its generic fibre is `X`. Take `T` to be the prime factors of `t`. A valuation subring `O` of `K`
with residue characteristic not in `T` contains `𝓞_K[1/t]`, and `𝒳 ×_{𝓞_K[1/t]} O` is a smooth
proper model over `O`.

Proof: from openai/math's `smooth_proper_geometricallyIrreducible_has_coefficient_model`, which
gives a smooth proper geometrically irreducible model of `X` over the subring of `K` generated
over `𝓞_K` by a finite set `s`; this subring lies in `O` when the residue characteristic of `O` is
not a prime factor of a common denominator of `s` (`exists_finset_subset_valuationSubring`), and
then the base change of the model to `O` is a good model. -/
theorem _root_.SectionConjecture.SmoothProjCurve.exists_finset_hasGoodReduction {K : Type}
    [Field K] [NumberField K] (X : SmoothProjCurve K) :
    ∃ T : Finset ℕ, ∀ O : ValuationSubring K,
      ringChar (IsLocalRing.ResidueField O) ∉ T → X.HasGoodReduction O := by
  obtain ⟨N, _, _, _⟩ := smooth_proper_geometricallyIrreducible_has_coefficient_model X.toOver
  obtain ⟨T, hT⟩ := exists_finset_subset_valuationSubring N.coefficients
  refine ⟨T, fun O hO ↦ ?_⟩
  let R := coefficientRing (𝓞 K) K N.coefficients
  have hR (y : K) (hy : y ∈ R) : y ∈ O := by
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hT O hO x hx
    | algebraMap r => exact mem_valuationSubring_of_isIntegral_int O r.isIntegral_coe
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let ι : R →+* O := R.val.toRingHom.codRestrict O.toSubring fun y ↦ hR y y.2
  let f := Spec.map (CommRingCat.ofHom ι)
  have h : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ f =
      genericBaseMap (𝓞 K) K N.coefficients := by
    rw [← Spec.map_comp]
    rfl
  have : GeometricallyConnected N.model.hom := ⟨fun _ _ y _ p q hp ↦ by
    have := GeometricallyIrreducible.geometrically_irreducibleSpace y p q hp
    infer_instance⟩
  exact ⟨{
    sch := (Over.pullback f).obj N.model
    proper := inferInstanceAs (IsProper (pullback.snd N.model.hom f))
    smooth := inferInstanceAs (Smooth (pullback.snd N.model.hom f))
    geometricallyConnected := inferInstanceAs (GeometricallyConnected (pullback.snd N.model.hom f))
    generic := ((Over.pullbackComp _ _).app N.model).symm ≪≫
      eqToIso (SmoothProjCurve.GoodModel.pullback_obj_congr h N.model) ≪≫ N.genericIso }⟩

end SectionConjecture.Standard
