import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The valuative criterion of separatedness with discrete valuation rings

Over a locally noetherian base, a morphism locally of finite type is separated as soon as the
uniqueness part of the valuative criterion holds for discrete valuation rings
(`Standard.isSeparated_of_valuativeCriterion_dvr`). Mathlib has the criterion with all valuation
rings (`AlgebraicGeometry.IsSeparated.of_valuativeCriterion`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

universe u

/-- **Standard result.** **The valuative criterion of separatedness with discrete valuation
rings.** Let `f : X ⟶ Y` be a morphism locally of finite type into a locally noetherian scheme.
If, for every discrete valuation ring `A` with fraction field `K`, two maps `Spec A ⟶ X` that
agree after composing with `f` and agree on `Spec K` are equal, then `f` is separated.

The Stacks Project, Tag 0207 (Lemma 32.15.2, (3) ⇒ (1)); A. Grothendieck, J. Dieudonné, EGA II,
Proposition 7.2.3 (the case of a locally noetherian source and a morphism locally of finite type,
with discrete valuation rings); R. Hartshorne, *Algebraic Geometry*, Exercise II.4.11 (for
noetherian `X`).

Proof in the literature. `X` is locally noetherian, so `f` is quasi-separated, and the diagonal
`Δ : X → X ×_Y X` is a quasi-compact immersion; it is closed as soon as its image is closed under
specialization. If `Δ(x) ⤳ z`, the closure of `Δ(x)` with its reduced structure is a noetherian
integral scheme, and its local ring at `z` is dominated by a discrete valuation ring `A` with the
same fraction field (Stacks, Tag 00PH). The two projections give two maps `Spec A ⟶ X` that agree
after `f` and on `Spec K`, so they are equal, and the closed point of `Spec A` maps into the
diagonal.

Searched Mathlib, TauCeti, openai/math and this project: Mathlib has the criterion with all
valuation rings (`AlgebraicGeometry.IsSeparated.of_valuativeCriterion`, Stacks 01L0), and the
header of `Mathlib/AlgebraicGeometry/ValuativeCriterion.lean` lists the reduction to discrete
valuation rings over a noetherian base as a future project; none of the others has it.

This needs further decomposition. -/
theorem isSeparated_of_valuativeCriterion_dvr {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f]
    (h : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      (a b : Spec (.of A) ⟶ X), a ≫ f = b ≫ f →
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ a =
        Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ b → a = b) :
    IsSeparated f := by
  sorry

end SectionConjecture.Standard
