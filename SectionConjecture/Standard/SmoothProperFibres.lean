import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Geometric connectedness of the fibres of a smooth proper morphism

Draft §4, `splitlocal.tex` l.29–31: the finite étale cover `𝒴_n → 𝒳` is smooth and proper over
`O_k`, and "the generic fibre is geometrically connected by the action of `T`, so the smooth
proper special fibre is geometrically connected too". Over a connected base, one geometrically
connected fibre of a smooth proper morphism makes all fibres geometrically connected.
-/

open CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard

open AlgebraicGeometry

universe u

/-- **Standard result.** Let `f : X → S` be smooth and proper, with `S` connected. If the base
change of `f` along one field point `Spec K → S` is geometrically connected, then `f` is
geometrically connected: all its fibres are.

The number of geometric connected components of the fibres of a proper flat morphism of finite
presentation with geometrically reduced fibres is locally constant on the base (Stacks Project,
Lemma 37.53.8, Tag 0E0N). A smooth morphism is flat and locally of finite presentation, with
smooth, hence geometrically reduced, fibres. Geometric connectedness of a fibre may be tested
after any extension of its residue field (Stacks Project, Lemma 33.7.3, Tag 054N), so the fibre
through the image of `Spec K` has one geometric connected component. As `S` is connected, every
fibre has one.

Searched Mathlib, TauCeti, openai/math and this project. Mathlib's `GeometricallyConnected` comes
with stability under base change and composition, and openai/math has descent of geometric
connectedness along surjective base changes. No Stein factorization and no connectedness theorem
for the fibres of a proper flat morphism was found.

This needs further decomposition. -/
theorem geometricallyConnected_of_smooth_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    [IsProper f] [ConnectedSpace S] {K : Type u} [Field K] (s : Spec (.of K) ⟶ S)
    [GeometricallyConnected (pullback.snd f s)] : GeometricallyConnected f := by
  sorry

end SectionConjecture.Standard
