import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Closed immersions are detected on the special fibre

Over a local ring `R`, a morphism `f : X → Y` with `X` universally closed and locally of finite
type and `Y` separated is a closed immersion as soon as it is one on the special fibre. Used for
the Abel map on good models (draft §2, `intnorms.tex` l.3–9).

Searched Mathlib, TauCeti and OAI: Mathlib has the characterizations of closed immersions by
finiteness and monomorphisms, but no fibrewise criterion.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

/-- **Standard result.** Let `R` be a local ring with residue field `κ`, and `f : X → Y` a
morphism of schemes over `Spec R`, with `X → Spec R` universally closed and locally of finite
type and `Y → Spec R` separated. If the base change `X_κ → Y_κ` of `f` to the closed point is a
closed immersion, so is `f`.
By The Stacks Project, Tag 05XA (More on Morphisms of Spaces, Lemma 76.49.3, applied to schemes),
there is an open `W ⊆ Spec R` such that `T → Spec R` factors through `W` exactly when `f_T` is a
closed immersion. Here `W` contains the closed point, so `W = Spec R`, since every point of
`Spec R` specializes to the closed point. For a noetherian local ring this is Tag 0AGM. -/
theorem isClosedImmersion_of_specialFibre {R : Type} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) [LocallyOfFiniteType X.hom]
    [UniversallyClosed X.hom] [IsSeparated Y.hom]
    (h : IsClosedImmersion ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R (IsLocalRing.ResidueField R))))).map f).left) :
    IsClosedImmersion f.left := by
  sorry

end SectionConjecture.Standard
