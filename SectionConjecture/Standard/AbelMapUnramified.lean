import SectionConjecture.Standard.PicardAbelMap

/-!
# The Abel map of a curve of positive genus is unramified

The Abel map `t ↦ [t - q]` of a smooth projective curve of positive genus into its Picard scheme
is a closed immersion (J. S. Milne, *Jacobian varieties*, Proposition 2.3). Its injectivity on
points is `PicBaseChange.IsAbelMap.injective_comp`. This file states the infinitesimal half, that
the Abel map is unramified, as a standard result.
-/

namespace SectionConjecture

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open PicBaseChange

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a field
`k` with a rational point `q`, of positive genus `h¹(X, 𝒪_X) ≠ 0`, and let `D` represent `Pic⁰`
of `X`. Then the Abel map `φ : X → D`, `t ↦ [t - q]` (`IsAbelMap`), is formally unramified.

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
Springer, 1986, Proposition 2.3: for a complete nonsingular curve `C` of genus `g > 0` over a
field and a rational point `P`, the map `f^P : C → J`, `Q ↦ [Q - P]`, is a closed immersion, so
it is unramified. Its proof passes to an algebraically closed field and translates to `Q = P`.
There the differential `T_P(C) → T_0(J) = H¹(C, 𝒪_C)` (Proposition 2.1) is dual to the evaluation
`Γ(C, Ω¹) → T_P(C)^∨` (Proposition 2.2), which is onto because `Γ(C, Ω¹(-P))` has dimension
`g - 1` by Riemann–Roch. Equivalently, the differential at `P` is the coboundary map of
`0 → 𝒪_C → 𝒪_C(P) → 𝒪_C(P)|_P → 0`, which is injective because `h⁰(𝒪_C(P)) = 1` in positive
genus.

Searched Mathlib, TauCeti and openai/math. openai/math identifies the tangent space of `D` at the
origin with `H¹(X, 𝒪_X)` (`PicCore.RepresentsZero.tangent`) and detects formal unramifiedness on
tangent spaces (`Scheme.Hom.formallyUnramified_iff_injective_relD`), but it does not compute the
differential of the Abel map; neither does Mathlib or TauCeti. This project shows that a
function with a single simple pole at a rational place forces genus zero
(`genus_eq_zero_of_single_simple_pole`), which gives `h⁰(𝒪_C(P)) = 1`.
This needs further decomposition: identify the differential of `φ` at each point with the
coboundary map above, through `PicCore.RepresentsZero.tangent`, then show that it is injective. -/
theorem Standard.formallyUnramified_of_isAbelMap {k : Type} [Field k] (X : SmoothProjCurve k)
    (hg : X.toSFT.X.𝒪.self.h X.toSFT.π 1 ≠ 0) {q : star k ⟶ X.toSFT} {D : AGp (Sp k)}
    {M : Lines X.toSFT (PicCore.over D.alg)} (r : RepresentsZero X.toSFT q D M)
    {φ : PicCore.over X.toSFT ⟶ PicCore.over D.alg} (hφ : IsAbelMap r φ) :
    FormallyUnramified φ.left := by
  sorry

end SectionConjecture
