module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.ExtendFiniteEtale
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.EssSurjFlatDescent

/-!
# Purity of the branch locus

A finite étale cover of an open subscheme of a regular Noetherian scheme extends to the whole
scheme if the open subscheme contains all points of codimension at most one (Zariski–Nagata).
-/

public section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **Standard result.** Zariski–Nagata purity of the branch locus.

Let `X` be a Noetherian scheme all of whose local rings are regular, and `U ⊆ X` an open
subscheme containing every point `x` with `dim 𝒪_{X,x} ≤ 1`. Every finite étale cover `V → U`
is the restriction of a finite étale cover `Y → X`.

Sources: the Stacks Project, Section 58.21 (Tag 0BJE): Lemma 58.21.3 (Tag 0BMA) says that purity
holds for regular local rings of dimension at least two, and Lemma 58.21.6 (Tag 0EY7) that finite
étale covers of `U` then extend to `X`. See also A. Grothendieck, *SGA 1*, Exp. X, Thm. 3.1 and
Cor. 3.3, and *SGA 2*, Exp. X, Thm. 3.4. -/
theorem exists_finiteEtale_isPullback_of_codim_two {X V : Scheme.{0}} [IsNoetherian X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (U : X.Opens)
    (hU : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ U)
    (r : V ⟶ U) [IsFinite r] [Etale r] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : V ⟶ Y),
      IsPullback j r q U.ι := by
  have hp : ∀ x : X, x ∉ U.ι.opensRange → HasPurity (X.presheaf.stalk x) := by
    intro x hx
    rw [Scheme.Opens.opensRange_ι] at hx
    have := hX x
    apply hasPurity_of_isRegularLocalRing
    exact Order.succ_le_of_lt (lt_of_not_ge (mt (hU x) hx))
  have hs := essSurj_finiteEtaleBaseChange_of_hasPurity U.ι hp
  obtain ⟨Y, q, j, hq, he, hj⟩ :=
    (Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_iff_exists_isPullback U.ι).mp hs V r
  exact ⟨Y, q, hq, he, j, hj.flip⟩

end SectionConjecture.Standard
