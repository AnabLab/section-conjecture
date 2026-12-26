module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.EssSurjFlatDescent
public import Mathlib.RingTheory.Henselian

/-!
# Lifting finite étale covers from the closed fibre

Finite étale covers of the closed fibre of a proper scheme over a henselian local ring lift to
the whole scheme (*SGA 1*, Exp. X, Thm. 2.1; Stacks Project, Tag 0A48).
-/

public section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **Standard result.** Finite étale covers of the closed fibre of a proper scheme over a
henselian local ring lift.

Let `A` be a henselian local ring, `X → Spec A` proper and `X₀` its closed fibre. Every finite
étale cover `Y₀ → X₀` is the base change of a finite étale cover `Y → X`.

This is the essential surjectivity in the Stacks Project, Lemma 58.9.1 (Tag 0A48): the functor
`Y ↦ Y ×_X X₀` from finite étale schemes over `X` to finite étale schemes over `X₀` is an
equivalence. For complete Noetherian `A` see also A. Grothendieck, *SGA 1*, Exp. X, Thm. 2.1:
finite étale covers extend uniquely to the formal completion along `X₀`, and are algebraic by
Grothendieck's existence theorem. The general case follows by Artin approximation and a limit
argument.

Identify the given closed fibre with the canonical pullback, apply essential surjectivity
to the transported cover, and transport the resulting square back along the isomorphism. -/
theorem exists_finiteEtale_isPullback_of_closedFiber {A : Type} [CommRing A]
    [HenselianLocalRing A] {X X₀ Y₀ : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (i : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
    (q₀ : Y₀ ⟶ X₀) [IsFinite q₀] [Etale q₀] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : Y₀ ⟶ Y),
      IsPullback j q₀ q i := by
  let e : X₀ ≅ pullback f (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)))) := h.isoPullback
  have he := isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f
  obtain ⟨Y, q, j, hq, hq', hsq⟩ :=
    (Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_iff_exists_isPullback
      (pullback.fst _ _)).mp he.essSurj Y₀ (q₀ ≫ e.hom)
  refine ⟨Y, q, hq, hq', j, ?_⟩
  apply IsPullback.flip
  refine hsq.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  rw [Iso.refl_hom, Category.comp_id]
  exact h.isoPullback_inv_fst.symm

end SectionConjecture.Standard
