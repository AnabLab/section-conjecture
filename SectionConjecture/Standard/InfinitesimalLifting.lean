import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import SectionConjecture.Standard.InfinitesimalLiftingLocal

/-!
# Infinitesimal lifting for smooth morphisms

A smooth morphism `f : X → Y` is formally smooth: morphisms to `X` from an affine scheme lift
along first-order thickenings of affine schemes over `Y`. Used for the jet scheme of an abelian
scheme (draft §2, `intnorms.tex` l.259–267: "using smoothness for local existence").
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Standard

/-- **Standard result.** **Infinitesimal lifting for smooth morphisms** (Stacks Project,
Tag 02H6, Lemma 37.11.7: a smooth morphism is formally smooth; Tag 02H0, Definition 37.11.1 of
formally smooth). Let `f : X → Y` be smooth and `g : D → D'` a surjective ring map whose kernel
has square zero, so that `Spec D' → Spec D` is a first-order thickening of affine schemes. If
`a : Spec D' → X` and `b : Spec D → Y` agree on `Spec D'`, then `a` extends to `Spec D → X`
over `b`.

Searched Mathlib (`AlgebraicGeometry/Morphisms/Smooth`, `RingTheory/Smooth`): it has formal
smoothness of algebras, which is the case of affine `X` and `Y`, but no lifting for morphisms of
schemes. Searched TauCeti and OAI: nothing. -/
theorem exists_lift_of_smooth {X Y : Scheme} (f : X ⟶ Y) [Smooth f] {D D' : Type} [CommRing D]
    [CommRing D'] (g : D →+* D') (hg : Function.Surjective g)
    (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) (a : Spec (.of D') ⟶ X)
    (b : Spec (.of D) ⟶ Y) (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  refine exists_lift_of_smooth_of_span f g hg h₂ a b h _ ?_ fun _ hr => hr
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨r, hr, hloc⟩ :=
    exists_localLift_of_smooth f g hg h₂ a b h (⟨m, hm.isPrime⟩ : PrimeSpectrum D)
  exact hr (hle (Ideal.subset_span hloc))

end SectionConjecture.Standard
