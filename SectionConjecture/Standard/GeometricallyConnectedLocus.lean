import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The locus of geometrically connected fibres of a proper flat morphism

For a proper, flat morphism of finite presentation with geometrically reduced fibres, the number
of geometric connected components of the fibres is locally constant on the base (Stacks Project,
Lemma 37.53.8, Tag 0E0N). So the points whose fibre is geometrically connected, those where this
number is `1`, form an open and closed subset of the base. Over a connected base, one
geometrically connected fibre then makes all fibres geometrically connected
(`SectionConjecture.Standard.geometricallyConnected_of_smooth_of_isProper`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry

universe u

/-- **Standard result.** Let `f : X ⟶ S` be proper, flat and of finite presentation, with
geometrically reduced fibres. Then the set of points `t` of `S` whose fibre `X_t` is geometrically
connected over the residue field `κ(t)` is open and closed in `S`.

Stacks Project, Lemma 37.53.8 (Tag 0E0N): under these hypotheses the function `n_{X/S}` counting
the geometric connected components of the fibres of `f` is locally constant. Its proof combines
the lower semicontinuity of `n_{X/S}` from Stein factorization (Lemma 37.53.7, Tag 0BUI) with the
equality `n_{X/S}(t) = dim_{κ(t)} H⁰(X_t, 𝒪)`, which holds because `H⁰(X_t, 𝒪)` is a finite
product of finite separable extensions of `κ(t)` when `X_t` is geometrically reduced (Lemma 33.9.3,
Tag 0BUG), and the upper semicontinuity of this dimension (Lemma 36.32.1, Tag 0BDN). The set here
is the level set `{t | n_{X/S}(t) = 1}`. A fibre is geometrically connected (Stacks Project,
Definition 33.7.1, Tag 0362) exactly when it has one geometric connected component: an empty
fibre has none, and it is not connected (Mathlib's `ConnectedSpace` asks for a point). Proper and
locally of finite presentation is proper and of finite presentation, and `GeometricallyReduced f`
says that every fibre of `f` is geometrically reduced.

Searched Mathlib, TauCeti, openai/math and this project for Stein factorization, for cohomology
and base change of `f_* 𝒪_X`, for Zariski's connectedness theorem and for counts of geometric
connected components of fibres. Mathlib has Zariski's main theorem but none of these. openai/math
proves openness of the geometrically connected locus only for pointed smooth projective families
over a locally Noetherian base
(`OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.ConnectedOpen`), and local
constancy of Euler characteristics of line bundles on the fibres of proper flat families
(`locallyNoetherian_properFlat_fiberEuler_isLocallyConstant`); neither gives the closedness of
the locus.

This needs further decomposition. -/
theorem isClopen_setOf_geometricallyConnected_fiber {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    IsClopen {t : S | GeometricallyConnected (f.fiberToSpecResidueField t)} := by
  sorry

end SectionConjecture.Standard
