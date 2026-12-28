import SectionConjecture.Standard.SturdyModel

/-!
# The semistable reduction theorem for curves

`exists_semistable_model` is the theorem of Deligne and Mumford that a smooth projective curve
over the fraction field of a discrete valuation ring has a semistable model after a finite
separable extension. The curve over the extension is described by its function field, the
compositum of the function field of the curve with the new constants.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- The curve over `K` with function field `M` **has potentially semistable reduction** over the
valuation ring `O` of `K`: there are a finite separable extension `L/K`, a discrete valuation ring
`O'` of `L` over `O`, and a semistable normal model over `O'` of the smooth projective curve over
`L` whose function field `N` is the compositum of `M` and `L`. -/
def HasPotentiallySemistableReduction (K M : Type) [Field K] [Field M] [Algebra K M]
    (O : ValuationSubring K) : Prop :=
  ∃ (L N : Type) (_ : Field L) (_ : Field N) (_ : Algebra K L) (_ : Algebra L N) (_ : Algebra M N)
    (O' : ValuationSubring L) (Y : SmoothProjCurve L) (η : SAV.spec L N ⟶ Y.toOver)
    (𝒴 : Y.NormalModel O'),
    FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
    (∀ a : K, algebraMap L N (algebraMap K L a) = algebraMap M N (algebraMap K M a)) ∧
    IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤ ∧
    IsDiscreteValuationRing O' ∧ O'.comap (algebraMap K L) = O ∧
    Flat η.left ∧ Mono η.left ∧ 𝒴.IsSemistable

/-- **Standard result.** The semistable reduction theorem for curves. Let `O` be a discrete
valuation ring with fraction field `K`, and `X` a smooth projective geometrically integral curve
over `K` with function field `M`. After a finite separable extension of `K` and for some
discrete valuation ring over `O`, the curve `X` has a semistable model.

P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math.
IHÉS 36 (1969), Corollary 2.7; Stacks Project, Tag 0CDN; Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Oxford, 2002, Theorem 10.4.3 (for genus at least `2`). The model can be taken normal and
projective over the base, as `NormalModel` asks: by Stacks, Tag 0CDG, the minimal regular model is
then semistable. As `X` is geometrically integral, the function field of `X_L` is the compositum of
`M` and `L`.

Searched Mathlib, TauCeti, openai/math and the Stacks dependency (at its present commit): TauCeti
has models over discrete valuation rings, numerical types of special fibres and the local model
of a node (`TauCeti/AlgebraicGeometry/Curves/StableReduction`, `.../Curves/Node`), but not the
theorem. This needs further decomposition. -/
theorem exists_semistable_model {K M : Type} [Field K] [Field M] [Algebra K M]
    (O : ValuationSubring K) [IsDiscreteValuationRing O] (X : SmoothProjCurve K)
    (η : SAV.spec K M ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    HasPotentiallySemistableReduction K M O := by
  sorry

end SectionConjecture.Standard
