import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Sections of abelian schemes over regular local rings
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

universe u

/-- **Standard result.** For an abelian scheme over a regular local ring, every point
over the fraction field extends to a section.

T. Keller, *On the Tate-Shafarevich group of Abelian schemes over higher dimensional bases
over finite fields*, [arXiv 1410.5293](https://arxiv.org/pdf/1410.5293#page=8), Theorem 3.3, second assertion. Apply the isomorphism
of sheaves on the smooth site to the base itself. The base here is regular, noetherian,
integral and separated. The theorem imposes no restriction on the characteristic.

Searched Mathlib, TauCeti and openai/math. In openai/math,
`AbelianScheme.HomExtension.neron_extension_of_abelian_hom` concerns homomorphisms of
abelian schemes, and `FunctionFieldBSD.NeronModels` works over curves over finite fields.
The DVR mapping property in `Standard.NeronMapping` requires a smooth source over a DVR. -/
theorem Standard.exists_section_of_abelianScheme_of_regularLocalRing
    {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
    [IsProper G.hom] [Smooth G.hom] [GeometricallyConnected G.hom]
    (x : Spec (.of F) ⟶ G.left) (hx : x ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ z : Spec (.of R) ⟶ G.left, z ≫ G.hom = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x := by
  sorry

end SectionConjecture
