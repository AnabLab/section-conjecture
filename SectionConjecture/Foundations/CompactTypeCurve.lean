import SectionConjecture.Foundations.Jacobian
import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Curves of compact type

A proper curve over an algebraically closed field is *of compact type* if it is reduced, its
irreducible components are smooth, any two of them meet in at most one point, transversally,
and the dual graph is a tree. For a nodal curve this says that `Pic⁰` is an abelian variety;
it is then the product of the Jacobians of the components (S. Bosch, W. Lütkebohmert,
M. Raynaud, *Néron Models*, Springer, 1990, §9.2, Example 8).

Used by the split of S1 (#1977, `Standard.exists_goodModel_specialFibre_splitting`): the stable
model of `D_E` has a special fibre of compact type, its components of positive genus are the
curves of the valuations `w_i`, and `Pic⁰` of the model is the good model of `J_E`.

`SchFT.CompactType X` records the components with their inclusions. Two different components
meet transversally in one point exactly when their scheme-theoretic intersection is a reduced
rational point. Since `X` is reduced and covered by the components, a point on two components
is then a node: with `I₁`, `I₂` the ideals of the two branches, the local ring is
`O/(I₁ ∩ I₂)`, and `O/(I₁ ∩ I₂) → O/I₁ × O/I₂` has cokernel `O/(I₁ + I₂) = κ`. A point on
three components would give a triangle in the dual graph. Properness of `X` follows, since the
finitely many components are proper and cover `X`.
-/

noncomputable section

namespace SectionConjecture.SchFT

open AlgebraicGeometry CategoryTheory Limits

variable {κ : Type} [Field κ]

/-- **A curve of compact type**, with its components. `X` is a reduced scheme of finite type
over `κ` (meant to be algebraically closed), covered by the images of closed immersions
`ι v : C v → X` over `κ` of finitely many smooth projective curves. Two different components
`C v`, `C w` either do not meet, or meet in a single reduced rational point: their fibre product
over `X` maps isomorphically to `Spec κ`. The *dual graph*, with an edge between two components
when they meet, is a tree.

So `X` is a connected nodal curve with smooth components and no cycles of components; see the
module docstring. -/
structure CompactType (X : SchFT κ) where
  /-- The index set of the components. -/
  V : Type
  [fintype : Fintype V]
  /-- The components. -/
  C : V → SmoothProjCurve κ
  /-- The inclusion of a component. -/
  ι : ∀ v, (C v).toOver.left ⟶ X.X
  ι_over : ∀ v, ι v ≫ X.π = (C v).toOver.hom
  isClosedImmersion : ∀ v, IsClosedImmersion (ι v)
  isReduced : IsReduced X.X
  /-- The components cover `X`. -/
  iUnion_range : ⋃ v, Set.range (ι v).base = Set.univ
  /-- Two different components meet in at most one point, transversally. -/
  meet : ∀ v w, v ≠ w →
    IsEmpty ↑(pullback (ι v) (ι w)) ∨ IsIso (pullback.fst (ι v) (ι w) ≫ (C v).toOver.hom)
  /-- The dual graph is a tree. -/
  isTree : (SimpleGraph.fromRel fun v w ↦ Nonempty ↑(pullback (ι v) (ι w))).IsTree

attribute [instance] CompactType.fintype

end SectionConjecture.SchFT
