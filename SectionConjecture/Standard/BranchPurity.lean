import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Purity of the branch locus

A finite étale cover of an open subscheme of a regular Noetherian scheme extends to the whole
scheme if the open subscheme contains all points of codimension at most one (Zariski–Nagata).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **Standard result.** Zariski–Nagata purity of the branch locus (needs further decomposition).

Let `X` be a Noetherian scheme all of whose local rings are regular, and `U ⊆ X` an open
subscheme containing every point `x` with `dim 𝒪_{X,x} ≤ 1`. Every finite étale cover `V → U`
is the restriction of a finite étale cover `Y → X`.

Sources: the Stacks Project, Section 58.21 (Tag 0BJE): Lemma 58.21.3 (Tag 0BMA) says that purity
holds for regular local rings of dimension at least two, and Lemma 58.21.6 (Tag 0EY7) that finite
étale covers of `U` then extend to `X`. See also A. Grothendieck, *SGA 1*, Exp. X, Thm. 3.1 and
Cor. 3.3, and *SGA 2*, Exp. X, Thm. 3.4.

Searched this project, Mathlib, TauCeti, openai/math and `pi1`: Mathlib and openai/math have
regular local rings, but no purity of the branch locus. -/
theorem exists_finiteEtale_isPullback_of_codim_two {X V : Scheme.{0}} [IsNoetherian X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (U : X.Opens)
    (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    (r : V ⟶ U) [IsFinite r] [Etale r] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : V ⟶ Y),
      IsPullback j r q U.ι := by
  sorry

end SectionConjecture.Standard
