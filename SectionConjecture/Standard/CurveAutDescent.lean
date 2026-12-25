import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Standard.CurveAutDescent.Coefficients
import SectionConjecture.Standard.CurveAutDescent.Algebraic
import SectionConjecture.Standard.CurveAutDescent.Restriction
import SectionConjecture.Standard.CurveAutDescent.Model

/-!
# Automorphisms of a curve of genus at least two are defined over a finite extension (N5b)

N5b of the split of S1 (#1977) by normal models. The automorphism clause of S1 concerns
automorphisms `τ_s` of `D_{ℂ_p}`. To extend them to a normal model over a discrete valuation
ring (N5a, `NormalModel.exists_extend_aut`), they must be defined over a finite extension of `E`
inside `ℂ_p`.
-/

noncomputable section

open scoped TensorProduct
open SectionConjecture.ConstantExtension

namespace SectionConjecture.Standard.CurveAutDescent

/-- Every image of an old function has a presentation over a finite extension:
all derivations of the new constants kill it, so a minimal relation for its
numerator and denominator has algebraic coefficients. -/
theorem exists_image_field {K F Ω M : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Field M] [Algebra Ω M]
    [Algebra K M] [IsScalarTower K Ω M]
    [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]
    [IsFractionRing (Ω ⊗[K] F) M] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ TauCeti.genus K F) (σ : M ≃ₐ[Ω] M) (x : F) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ σ (inc (K := K) Ω M x) ∈
      IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M)) := by
  have := tensor_domain Ω hF
  have hM : IsCurveFunctionField Ω M := curve hF M
  refine exists_fraction_of_deriv_zero _ fun D ↦ ?_
  obtain ⟨d, ha, hd⟩ := exists_constant_deriv K F M D
  refine ⟨d, ha, hd, ?_⟩
  rw [deriv_commutes hF hM hg σ D d ha hd, hd, map_zero]

end SectionConjecture.Standard.CurveAutDescent

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
open SectionConjecture.ConstantExtension

namespace SectionConjecture.Standard.CurveAutDescent

variable {K Ω F M : Type} [Field K] [Field F] [Algebra K F] [Field Ω] [Algebra K Ω]
  [Field M] [Algebra Ω M] [Algebra (Ω ⊗[K] F) M]
  [IsScalarTower Ω (Ω ⊗[K] F) M] [IsFractionRing (Ω ⊗[K] F) M]

/-- Restrict the field automorphism and pass back to the smooth proper model. -/
theorem exists_model_descent (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left)
    (τ : Aut (X.baseChange Ω)) (σ : M ≃ₐ[Ω] M)
    (hσ : tensorGenericPoint (k := Ω) (L := M) η ≫ τ.hom =
      SAV.specMap σ.toAlgHom ≫ tensorGenericPoint (k := Ω) (L := M) η)
    (L : IntermediateField K Ω) {N : Type} [Field N] [Algebra L N] [Algebra (L ⊗[K] F) N]
    [IsScalarTower L (L ⊗[K] F) N] [IsFractionRing (L ⊗[K] F) N]
    (i : N →ₐ[L] M)
    (hi : i.toRingHom.comp (inc (K := K) (E := F) L N) = inc (K := K) (E := F) Ω M)
    (hr : i.fieldRange = IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M)))
    (hf : ∀ x : F, σ (inc (K := K) Ω M x) ∈
        IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M)))
    (hb : ∀ x : F, σ.symm (inc (K := K) Ω M x) ∈
        IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M))) :
    ∃ τL : Aut (X.baseChange L),
      τ.hom.left ≫ SmoothProjCurve.baseChangeProj X.toOver L.val =
        SmoothProjCurve.baseChangeProj X.toOver L.val ≫ τL.hom.left := by
  obtain ⟨σL, heq⟩ := exists_restrict i _ hr (σ.restrictScalars L) hf hb
  obtain ⟨τL, hτL⟩ := exists_model_iso_of_field_aut (X.baseChangeModel L)
    (tensorGenericPoint (k := L) (L := N) η)
    ⟨tensorGenericPoint_flat η hη.1, tensorGenericPoint_mono η hη.2⟩ σL
  refine ⟨τL, model_aut_baseChangeProj_of_field_compat X η hη.1 L.val i.toRingHom hi
    ?_ τ τL σ σL hσ hτL heq⟩
  exact RingHom.ext fun x ↦ (i.commutes x).trans (IsScalarTower.algebraMap_apply L Ω M x)

end SectionConjecture.Standard.CurveAutDescent

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Standard Standard.CurveAutDescent ConstantExtension

/-- **Standard result.** (N5b of the split of S1, #1977.) Let `X` be a smooth projective curve of
genus at least `2` over a field `K` of characteristic `0`, with function field `F`, and `Ω ⊇ K`
an algebraically closed field. Every automorphism `τ` of `X_Ω` is the base change of an
automorphism `τ_L` of `X_L` for a finite extension `L` of `K` inside `Ω`: the projection
`X_Ω → X_L` intertwines `τ` and `τ_L`.

For the automorphism scheme approach see Deligne and Mumford, *The irreducibility of the
space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Theorem 1.11.

We work on the fraction field of `Ω ⊗[K] F`. The coefficient derivations preserve all
local rings, so their differences with their conjugates give regular vector fields.
These vanish by Riemann–Hurwitz. A minimal-support relation then descends each image
of a field generator to a finite extension. Using a common extension for the generators
and their inverse images gives an automorphism there, which extends uniquely to the
smooth proper curve. -/
theorem exists_aut_descent {K : Type} [Field K] [CharZero K] (X : SmoothProjCurve K)
    {F : Type} [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hg : 2 ≤ TauCeti.genus K F) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (τ : Aut (X.baseChange Ω)) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (τL : Aut (X.baseChange L)),
      τ.hom.left ≫ baseChangeProj X.toOver L.val =
        baseChangeProj X.toOver L.val ≫ τL.hom.left := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := tensor_domain Ω hF
  let M := FractionRing (Ω ⊗[K] F)
  obtain ⟨σ, hσ⟩ := exists_field_aut_of_model_iso (X.baseChangeModel Ω)
    (tensorGenericPoint (k := Ω) (L := M) η)
    ⟨tensorGenericPoint_flat η hη.1, tensorGenericPoint_mono η hη.2⟩ τ
  obtain ⟨L, hL, hf, hb⟩ := exists_common_field hF σ (exists_image_field hF hg)
  have := tensor_domain L hF
  let N := FractionRing (L ⊗[K] F)
  obtain ⟨i, hi, hr⟩ := exists_fraction_embedding (M := M) (F := F) L N
  exact ⟨L, hL, exists_model_descent X η hη τ σ hσ L i hi hr hf hb⟩

end SectionConjecture.SmoothProjCurve
