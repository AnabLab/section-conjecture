import SectionConjecture.Curves.FunctionField
import SectionConjecture.Standard.NormalizationGeneric

/-!
# The integral closure of `O[g]` in a function field

The commutative algebra of the charts of the normalization of `ℙ¹_O` in a function field `F/K`, for
N1a.2 (#1977, `Standard/NormalModelRealize.lean`).

`O ⊆ K` is a discrete valuation ring and `A` a polynomial ring over `O` in one variable (`e`), with
a map to `F` that sends the variable to a transcendental element `g`. `B` is a ring between `A` and
`F` that is integrally closed in `F`; for a chart, `B` is the ring of functions on an open part of
the curve. Then the integral closure `C` of `A` in `B` is the integral closure of `A` in `F`, and

* `finite_and_isIntegrallyClosed`: `C` is finite over `A`, and integrally closed;
* `range_algebraMap_integralClosure`: the image of `C` in `F` is the integral closure of `O[g]`.
-/

noncomputable section

namespace SectionConjecture.Normalization

open MvPolynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F] {O : ValuationSubring K}
  {σ : Type} [Unique σ] {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra A F]
  [Algebra B F] [IsScalarTower A B F] (e : MvPolynomial σ O ≃+* A)
  (heC : ∀ x : O, algebraMap A F (e (C x)) = algebraMap K F x)
  (heX : Transcendental K (algebraMap A F (e (X default))))

include heC in
/-- The map `A → F` is the evaluation of polynomials at the value of the variable. -/
theorem algebraMap_equiv_eq (p : MvPolynomial σ O) :
    algebraMap A F (e p) =
      aeval (fun _ : σ => algebraMap A F (e (X default))) (map O.subtype p) := by
  induction p using MvPolynomial.induction_on with
  | C x => rw [heC, map_C, aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_X, map_mul, aeval_X,
      Subsingleton.elim i default]

include heC heX in
/-- The map `A → F` is injective, as the value of the variable is transcendental. -/
theorem algebraMap_injective_of_transcendental : Function.Injective (algebraMap A F) := by
  have hind : AlgebraicIndependent K (fun _ : σ => algebraMap A F (e (X default))) :=
    algebraicIndependent_unique_type_iff.mpr heX
  have h : Function.Injective fun p => algebraMap A F (e p) := by
    rw [funext (algebraMap_equiv_eq e heC)]
    exact Function.Injective.comp (g := aeval _) hind (map_injective _ Subtype.val_injective)
  intro x y hxy
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  exact congrArg e (h hxy)

omit [Unique σ] in
include e in
/-- A polynomial ring over `O` is a domain. -/
theorem isDomain_of_equiv : IsDomain A := e.symm.injective.isDomain e.symm.toRingHom

include e in
/-- A polynomial ring over a discrete valuation ring is noetherian. -/
theorem isNoetherianRing_of_equiv [IsDiscreteValuationRing O] : IsNoetherianRing A :=
  isNoetherianRing_of_ringEquiv _ e

omit [Unique σ] in
include e in
/-- A polynomial ring over a discrete valuation ring is integrally closed (it is factorial). -/
theorem isIntegrallyClosed_of_equiv [IsDiscreteValuationRing O] : IsIntegrallyClosed A :=
  IsIntegrallyClosed.of_equiv e

include heC heX in
/-- `F` is finite over the fraction field of `A`. -/
theorem finiteDimensional_fractionRing (hF : TauCeti.IsFunctionField K F) (L : Type) [Field L]
    [Algebra A L] [IsFractionRing A L] [Algebra L F] [IsScalarTower A L F] :
    FiniteDimensional L F := by
  have := hF.finiteDimensional_adjoin heX
  refine finiteDimensional_of_forall_exists (E₁ := IntermediateField.adjoin K
    {algebraMap A F (e (X default))}) fun x => ?_
  have hK (x : O) : (algebraMap K F x) ∈ (algebraMap L F).fieldRange :=
    ⟨algebraMap A L (e (C x)), by rw [← IsScalarTower.algebraMap_apply, heC]⟩
  let E : IntermediateField K F := (algebraMap L F).fieldRange.toIntermediateField fun c => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    rw [map_div₀]
    exact div_mem (hK a) (hK b)
  have hE : IntermediateField.adjoin K {algebraMap A F (e (X default))} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr
      ⟨algebraMap A L (e (X default)), (IsScalarTower.algebraMap_apply A L F _).symm⟩
  exact hE x.2

section

variable [CharZero K] [IsDiscreteValuationRing O] [IsIntegrallyClosedIn B F]

include e heC heX in
/-- The integral closure of `A` in `B` is finite over `A`, and integrally closed: `A` is noetherian
and integrally closed, and `F` is a finite separable extension of its fraction field (M. Atiyah,
I. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969, Proposition 5.17). -/
theorem finite_and_isIntegrallyClosed (hF : TauCeti.IsFunctionField K F) :
    Module.Finite A (integralClosure A B) ∧ IsIntegrallyClosed (integralClosure A B) := by
  have := isDomain_of_equiv e
  have := isNoetherianRing_of_equiv e
  have := isIntegrallyClosed_of_equiv e
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (algebraMap_injective_of_transcendental e heC heX)
  let _ : Algebra (FractionRing A) F := FractionRing.liftAlgebra A F
  have := finiteDimensional_fractionRing e heC heX hF (FractionRing A)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (FractionRing A) :=
    (algebraMap (FractionRing A) F).charZero_iff (algebraMap (FractionRing A) F).injective |>.mpr
      inferInstance
  have : IsIntegralClosure (integralClosure A B) A F := isIntegralClosure_integralClosure
  refine ⟨IsIntegralClosure.finite A (FractionRing A) F (integralClosure A B), ?_⟩
  have : IsIntegrallyClosed (integralClosure A F) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  exact IsIntegrallyClosed.of_equiv
    (IsIntegralClosure.equiv A (integralClosure A F) F (integralClosure A B)).toRingEquiv

end

include e heC in
/-- The image in `F` of the integral closure of `A` in `B` is the integral closure of `O[g]`. -/
theorem range_algebraMap_integralClosure [Algebra O F] [IsScalarTower O K F]
    [IsIntegrallyClosedIn B F] (g : F) (hg : algebraMap A F (e (X default)) = g) :
    Set.range (algebraMap (integralClosure A B) F) =
      Set.range (algebraMap (integralClosure (Algebra.adjoin O {g}) F) F) := by
  have hc : IsIntegralClosure (integralClosure A B) A F := isIntegralClosure_integralClosure
  have hO (x : O) : algebraMap A F (e (C x)) = algebraMap O F x := by
    rw [heC, IsScalarTower.algebraMap_apply O K F]; rfl
  have h1 (a : A) : ∃ b : Algebra.adjoin O {g},
      algebraMap (Algebra.adjoin O {g}) F b = algebraMap A F a := by
    suffices h : algebraMap A F a ∈ Algebra.adjoin O {g} from ⟨⟨_, h⟩, rfl⟩
    obtain ⟨p, rfl⟩ := e.surjective a
    induction p using MvPolynomial.induction_on with
    | C x => rw [hO]; exact Subalgebra.algebraMap_mem _ x
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, Subsingleton.elim i default, hg]
      exact mul_mem hp (Algebra.self_mem_adjoin_singleton O g)
  have h2 (b : Algebra.adjoin O {g}) :
      ∃ a : A, algebraMap A F a = algebraMap (Algebra.adjoin O {g}) F b := by
    obtain ⟨b, hb⟩ := b
    change ∃ a : A, algebraMap A F a = b
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ⟨_, hg.trans (Set.mem_singleton_iff.mp hx).symm⟩
    | algebraMap x => exact ⟨_, hO x⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, map_mul _ _ _⟩
  ext x
  refine (hc.isIntegral_iff (x := x)).symm.trans (Iff.trans ?_
    (IsIntegralClosure.isIntegral_iff (R := Algebra.adjoin O {g})
      (A := integralClosure (Algebra.adjoin O {g}) F)))
  exact ⟨isIntegral_of_forall_exists h1, isIntegral_of_forall_exists h2⟩

end SectionConjecture.Normalization
