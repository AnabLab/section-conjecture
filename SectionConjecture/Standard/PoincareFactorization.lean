import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Factoring through the image of a homomorphism of abelian varieties, up to isogeny

Poincaré's complete reducibility theorem in the form used for the norm on the geometric special
fibres of the row covers (draft §4, `splitlocal.tex` l.151–156, for
`SplitPieces.exists_specialFibre_splitting_row`): over an algebraically closed field, a
homomorphism `f : A → C` of abelian varieties whose image lies in the image of `g : B → C`
factors through `g` up to multiplication by some `d > 0`.

Abelian varieties over `κ` are group objects in schemes over `Spec κ` which are proper, smooth
and geometrically connected, as in `AV.torsionScheme_finite_flat`; their `κ`-points are the
morphisms from the unit `𝟙_ = Spec κ`. The residue fields of interest have characteristic `p`.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace SectionConjecture.Standard

/-- **Standard result.** Poincaré's complete reducibility theorem, in the form: over an
algebraically closed field `κ`, a homomorphism `f : A → C` of abelian varieties whose image lies
in the image of a homomorphism `g : B → C` factors through `g` up to isogeny. That is, there are
a homomorphism `u : A → B` and `d > 0` with `f ∘ [d] = g ∘ u` (written `[d] ≫ f = u ≫ g`). The
images are compared on `κ`-points, and abelian varieties are group objects over `Spec κ` which
are proper, smooth and geometrically connected.

D. Mumford, *Abelian Varieties*, §19, Theorem 1 (Poincaré's complete reducibility theorem);
J. S. Milne, *Abelian Varieties* (v2.00, 2008), Proposition 10.1 and its proof, Proposition 7.1
and Remark 8.6. In the category of abelian varieties up to isogeny every object is a finite
direct sum of simple objects (Milne, *op. cit.*, Chapter II, §2, p. 78, from Proposition 10.1),
so every epimorphism there splits, and `f` factors through the image of `g`. Directly: let `B'`
be a complement in `B` of the identity component of `ker g`, so that `B'` and that component
generate `B` and meet in a finite group (Proposition 10.1 and its proof). Then `g` restricts to
an isogeny `g' : B' → g(B)` (Proposition 7.1). Its kernel is a finite commutative group scheme,
killed by its order `d` (P. Deligne; J. Tate, F. Oort, *Group schemes of prime order*,
Ann. Sci. Éc. Norm. Sup. 3 (1970), §1), so there is `v : g(B) → B'` with `v g' = [d]`
(Remark 8.6), and then `g' v = [d]` as `g'` is onto. As `f(A) ⊆ g(B)`, `u = v ∘ f` works.

Searched Mathlib, TauCeti, openai/math and this repository; none of them has this statement.
Pieces exist: `Standard.exists_poincare_complement` gives complements of abelian subvarieties of an
`SAV.AbVar` in every characteristic, and openai/math's `AbelianScheme.isogeny_multiple_descent`
(`OAI/AlgebraicGeometry/Picard/PoincareBundle/Epi.lean`) factors `n`-th multiples of homomorphisms
through an isogeny whose kernel lies in `A[n]`, in every characteristic. The inverse of an isogeny
up to `[d]` in this repository (`Standard.exists_isogeny_inverse`,
`Standard.IsogenyFactor.exists_comp_eq_nsmul`) and the integral idempotents of
`Phase2/PoincareIdempotent.lean` are proved in characteristic `0` only.

This needs further decomposition. -/
theorem exists_pow_comp_eq_comp_of_points {κ : Type} [Field κ] [IsAlgClosed κ]
    {A B C : Over (Spec (.of κ))} [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyConnected A.hom] [GrpObj B] [IsProper B.hom] [Smooth B.hom]
    [GeometricallyConnected B.hom] [GrpObj C] [IsProper C.hom] [Smooth C.hom]
    [GeometricallyConnected C.hom] (f : A ⟶ C) (g : B ⟶ C) [IsMonHom f] [IsMonHom g]
    (h : ∀ x : 𝟙_ (Over (Spec (.of κ))) ⟶ A, ∃ y : 𝟙_ (Over (Spec (.of κ))) ⟶ B,
      x ≫ f = y ≫ g) :
    ∃ (u : A ⟶ B) (d : ℕ), IsMonHom u ∧ 0 < d ∧ ((𝟙 A) ^ d) ≫ f = u ≫ g := by
  sorry

end SectionConjecture.Standard
