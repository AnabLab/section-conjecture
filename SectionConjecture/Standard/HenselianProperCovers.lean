import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Henselian

/-!
# Lifting finite étale covers from the closed fibre

Finite étale covers of the closed fibre of a proper scheme over a henselian local ring lift to
the whole scheme (*SGA 1*, Exp. X, Thm. 2.1; Stacks Project, Tag 0A48).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **Standard result.** Finite étale covers of the closed fibre of a proper scheme over a
henselian local ring lift (needs further decomposition).

Let `A` be a henselian local ring, `X → Spec A` proper and `X₀` its closed fibre. Every finite
étale cover `Y₀ → X₀` is the base change of a finite étale cover `Y → X`.

This is the essential surjectivity in the Stacks Project, Lemma 58.9.1 (Tag 0A48): the functor
`Y ↦ Y ×_X X₀` from finite étale schemes over `X` to finite étale schemes over `X₀` is an
equivalence. For complete Noetherian `A` see also A. Grothendieck, *SGA 1*, Exp. X, Thm. 2.1:
finite étale covers extend uniquely to the formal completion along `X₀`, and are algebraic by
Grothendieck's existence theorem. The general case follows by Artin approximation and a limit
argument.

Searched this project, Mathlib, TauCeti, openai/math and `pi1`: openai/math has étale proper base
change for cohomology with torsion coefficients (`EtProperBaseChange`), which gives full
faithfulness, but not the lifting of covers. -/
theorem exists_finiteEtale_isPullback_of_closedFiber {A : Type} [CommRing A]
    [HenselianLocalRing A] {X X₀ Y₀ : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (i : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
    (q₀ : Y₀ ⟶ X₀) [IsFinite q₀] [Etale q₀] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : Y₀ ⟶ Y),
      IsPullback j q₀ q i := by
  sorry

end SectionConjecture.Standard
