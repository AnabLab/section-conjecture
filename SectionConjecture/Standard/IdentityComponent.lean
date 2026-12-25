import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Henselian

/-!
# The connected–étale sequence of a finite flat group scheme

Draft §4, `splitlocal.tex` l.14–20 and l.22–26: over the henselian ring `O_k`, the finite flat
group scheme `G = 𝒜[p^n]` has the connected–étale sequence `0 → G⁰ → G → G^ét → 0`, and the
finite étale cover `𝒴_n → 𝒳` is the push-out of the division torsor by `G → G^ét`
(`SplitLocal.exists_finiteEtaleCover` in `PartI/SplitNear/EtaleTower.lean`, through
`AV.exists_etaleFactor_pow` in `PartI/SplitNear/EtaleFactor.lean`).
-/

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

open AlgebraicGeometry

universe u

/-- **Standard result.** (The connected–étale sequence.) Let `R` be a henselian local ring and
`G` a finite locally free commutative group scheme over `R`. The connected component `G⁰` of the
identity of `G` is the kernel of a surjective homomorphism `G → G^ét` onto a finite étale group
scheme over `R`: there is an exact sequence `0 → G⁰ → G → G^ét → 0`. Here the kernel is the
scheme-theoretic kernel `G ×_{G^ét} Spec R` of `G → G^ét` along the unit section.

J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§1.4. A finite algebra over a henselian local ring is a finite product of local rings (Stacks
Project, Lemma 10.153.3, Tag 04GG; J. S. Milne, *Étale cohomology*, Princeton 1980, Ch. I, §4).
So `G` is the disjoint union of finitely many open and closed connected components, each the
spectrum of a local ring. The component `G⁰` through the unit section is an open and closed
subgroup scheme, finite locally free over `R`, and the quotient `G^ét = G/G⁰` is finite étale
over `R`, with `G → G^ét` faithfully flat of kernel `G⁰`.

Searched Mathlib, TauCeti, openai/math and this project. openai/math lifts maps from the
special fibre of a finite scheme to a finite étale scheme over a henselian local ring
(`OAI.AlgebraicGeometry.Isogenies.NeighborCounting.Intrinsic.ComponentLift`, from
`OAI.Algebra.LocalRing.HenselianLifting`), but takes the component map on the special fibre
as given; it builds a connected–étale decomposition only for ordinary torsion
(`OAI.AlgebraicGeometry.Isogenies.NeighborCounting.OrdinaryComponentLift`). TauCeti
shows that an affine group scheme of finite type over a noetherian ring has finitely many
connected components (`TauCeti.AlgebraicGeometry.AffineGroupScheme.Components.Finite`) and leaves
the component group for later. None of them constructs `G^ét` or identifies `G⁰` as a kernel.

This needs further decomposition. -/
theorem exists_connected_etale_sequence {R : Type u} [CommRing R] [HenselianLocalRing R]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G] [IsFinite G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    ∃ (E : Over (Spec (.of R))) (_ : GrpObj E) (π : G ⟶ E), IsMonHom π ∧ IsFinite E.hom ∧
      Etale E.hom ∧ Surjective π.left ∧ ConnectedSpace (pullback π η[E]).left := by
  sorry

end SectionConjecture.Standard
