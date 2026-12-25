import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.AbelMapUnramified

/-!
# The Abel–Jacobi map of a curve of positive genus is injective and unramified

The two halves of the proof that the Abel–Jacobi map of a curve of positive genus is a closed
immersion (`Standard.isClosedImmersion_abelJacobi`): it is injective on points over every field,
and it is unramified. A proper, universally injective, unramified morphism is a closed immersion
(`isClosedImmersion_of_universallyInjective_of_formallyUnramified`): its diagonal is a surjective
open immersion, so the morphism is a monomorphism, and a proper monomorphism is a closed
immersion (Mathlib's `IsClosedImmersion.iff_isProper_and_mono`, Stacks Tag 04XV).

Searched Mathlib, TauCeti and OAI for the two halves: OAI constructs Picard schemes of curves and
their Abel maps (`OAI.AlgebraicGeometry.FunctionFieldBSD`), and this project proves that one
based Abel map separates the points over extensions of the base field in characteristic zero
(`SmoothProjCurve.exists_abel_injective`), but neither half was proved for an Albanese morphism.
Here the Abel map into the Picard scheme factors through the Abel–Jacobi map
(`JacobianData.exists_comp_eq_isAbelMap`) and separates the points over every field in every
characteristic (`PicBaseChange.IsAbelMap.injective_comp`), which gives the first half. The
second half reduces to the standard result that this Abel map is unramified
(`Standard.formallyUnramified_of_isAbelMap`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

/-- A proper, universally injective, formally unramified morphism of schemes is a closed
immersion: it is a proper monomorphism (Stacks Tag 04XV). -/
theorem isClosedImmersion_of_universallyInjective_of_formallyUnramified {X Y : Scheme}
    (f : X ⟶ Y) [IsProper f] [UniversallyInjective f] [FormallyUnramified f] :
    IsClosedImmersion f := by
  have : Surjective (pullback.diagonal f) := (UniversallyInjective.iff_diagonal f).mp ‹_›
  have : IsIso (pullback.diagonal f) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ‹_›⟩
  have : Mono f := (pullback.isIso_diagonal_iff f).mp ‹_›
  exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨‹_›, ‹_›⟩

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a
field `K` whose Jacobian `J` has positive dimension (that is, `X` has positive genus), `L/K` a
field and `x₀ ∈ X(L)`. Then the Abel–Jacobi map `X_L → J_L` based at `x₀` is injective on
`Ω`-valued points for every field `Ω`.
The map has the Albanese property for `(X_L, x₀)`, so it is the canonical map `x ↦ [x - x₀]`
up to an isomorphism (J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*,
Cornell–Silverman eds., Springer, 1986, Proposition 6.1), and this stays true over `Ω`. If two
`Ω`-points `x ≠ y` had the same image, then `x - y` would be a principal divisor, and a curve
with two distinct linearly equivalent points is rational, of genus `0` (R. Hartshorne,
*Algebraic Geometry*, Example II.6.10.1; this is the injectivity step in the proof of Milne,
*loc. cit.*, Proposition 2.3).
Proof: from `PicBaseChange.IsAbelMap.injective_comp` and `JacobianData.exists_comp_eq_isAbelMap`. -/
theorem injective_abelJacobi_comp {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (hg : 0 < 𝒥.J.dim) (L : Type) [Field L] [Algebra K L]
    (x₀ : X.Point L) (Ω : Type) [Field Ω] :
    Function.Injective (fun g : Spec (.of Ω) ⟶ (X.baseChange L).left ↦
      g ≫ (𝒥.abelJacobi L x₀).left) := by
  obtain ⟨D, M, hprop, hconn, r, φ, ψ, hφ, hψ⟩ := 𝒥.exists_comp_eq_isAbelMap L x₀
  have : IsProper D.alg.π := hprop.isProper
  have : GeometricallyConnected D.alg.π := hconn
  intro g₁ g₂ h
  refine hφ.injective_comp (X.baseChangeModel L)
    ((JacobianGenus.h_sftBaseChange X L).trans_ne (𝒥.h_one_ne_zero hg)) Ω ?_
  change g₁ ≫ φ.left = g₂ ≫ φ.left
  rw [← hψ, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ ψ) h

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a
field `K` whose Jacobian `J` has positive dimension (that is, `X` has positive genus), `L/K` a
field and `x₀ ∈ X(L)`. Then the Abel–Jacobi map `X_L → J_L` based at `x₀` is unramified.
The map has the Albanese property for `(X_L, x₀)`, so it is the canonical map `x ↦ [x - x₀]`
up to an isomorphism (J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*,
Cornell–Silverman eds., Springer, 1986, Proposition 6.1). Being unramified can be checked over
an algebraic closure of `L`, where it says that the map is injective on tangent spaces at closed
points; the tangent map at `Q` is dual to the evaluation `H⁰(X, Ω¹) → Ω¹ ⊗ κ(Q)`, which is
onto because the canonical linear system of a curve of positive genus has no base points
(Milne, *loc. cit.*, proof of Proposition 2.3; R. Hartshorne, *Algebraic Geometry*,
Lemma IV.5.1 for genus at least `2`, the canonical divisor being `0` in genus `1`).
Proof: from `Standard.formallyUnramified_of_isAbelMap` and `JacobianData.exists_comp_eq_isAbelMap`.
-/
theorem formallyUnramified_abelJacobi {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (hg : 0 < 𝒥.J.dim) (L : Type) [Field L] [Algebra K L]
    (x₀ : X.Point L) : FormallyUnramified (𝒥.abelJacobi L x₀).left := by
  obtain ⟨D, M, -, -, r, φ, ψ, hφ, hψ⟩ := 𝒥.exists_comp_eq_isAbelMap L x₀
  have : FormallyUnramified φ.left := Standard.formallyUnramified_of_isAbelMap
    (X.baseChangeModel L) ((JacobianGenus.h_sftBaseChange X L).trans_ne (𝒥.h_one_ne_zero hg)) r hφ
  rw [← hψ] at this
  exact @FormallyUnramified.of_comp _ _ _ _ ψ this

/-- The Abel–Jacobi map `X_L → J_L` of a curve of positive genus is universally injective: it is
injective on points with values in every field (Stacks Tag 01S4). -/
theorem universallyInjective_abelJacobi {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (hg : 0 < 𝒥.J.dim) (L : Type) [Field L] [Algebra K L]
    (x₀ : X.Point L) : UniversallyInjective (𝒥.abelJacobi L x₀).left :=
  ((tfae_universallyInjective (𝒥.abelJacobi L x₀).left).out 1 2).mpr
    (injective_abelJacobi_comp 𝒥 hg L x₀)

/-- The Abel–Jacobi map `X_L → J_L` is proper: `X_L` is proper over `L` and `J_L` is
separated. -/
theorem isProper_abelJacobi {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) :
    IsProper (𝒥.abelJacobi L x₀).left := by
  have : IsProper (X.baseChange L).hom :=
    inferInstanceAs (IsProper (pullback.snd X.toOver.hom (Spec.map (CommRingCat.ofHom
      (algebraMap K L)))))
  have : IsProper ((𝒥.abelJacobi L x₀).left ≫ (𝒥.J.baseChange L).toOver.hom) := by
    rw [Over.w]
    infer_instance
  exact IsProper.of_comp _ (𝒥.J.baseChange L).toOver.hom

end SectionConjecture.Standard
