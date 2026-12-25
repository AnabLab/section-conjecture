import SectionConjecture.Curves.Places
import SectionConjecture.Standard.RatFuncConstantExtensionAux

/-!
# Rational function fields under an extension of the constants

Let `k₀ ⊆ K` with `k₀` algebraically closed, `T₀ ≅ k₀(t)`, `T ≅ K(t)`, and `T` generated over `K`
by the image of `T₀`. Then `T₀ → T` is isomorphic to the inclusion `k₀(s) ⊆ K(s)` for the image
`s` of a generator of `T₀` (`RatFuncConstantExtension.exists_algEquiv_ratFunc`; no Lüroth theorem
is needed). This file records three standard facts about that inclusion:

* `RatFuncConstantExtension.mem_range_of_isAlgebraic`: `T₀` is algebraically closed in `T`;
* `RatFuncConstantExtension.existsUnique_place_above`: every place of `T₀/k₀` has exactly one
  place of `T/K` above it, and it is unramified;
* `RatFuncConstantExtension.restrict_trivial_or_place`: every place of `T/K` restricts to `T₀`
  either trivially or as a place of `T₀/k₀`, without ramification.
-/

namespace SectionConjecture.Standard.RatFuncConstantExtension

/-- **Standard result.** `k₀(t)` is algebraically closed in `K(t)` when `k₀` is algebraically
closed. Here `T₀ ≅ k₀(t)`, `T ≅ K(t)` and `T` is generated over `K` by `T₀`; then `T₀ = k₀(s)` and
`T = K(s)` for the image `s` of a generator of `T₀`.

Since `k₀` is algebraically closed, `K/k₀` is a regular extension; `k₀(s)` is free from `K` over
`k₀` because `s` is transcendental over `K`. A compositum of a regular extension with a free
extension is regular over the latter: S. Lang, *Algebra*, rev. 3rd ed., GTM 211, Ch. VIII, §4,
Thm. 4.12 (applied to `K` and `L = k₀(s)`), so `K(s)/k₀(s)` is regular, and in particular
`k₀(s)` is algebraically closed in `K(s)`. Elementarily: an element `f` of `K(s)` algebraic over
`k₀[s]` has its poles at roots of the leading coefficient of an equation, hence at points of `k₀`;
after clearing them `f` becomes a polynomial whose values at all points of `k₀` are algebraic
over `k₀`, hence in `k₀`, and interpolation puts its coefficients in `k₀`.

Searched Mathlib (`IntermediateField.LinearDisjoint`, `Algebra.TensorProduct`,
`FieldTheory/RatFunc`), TauCeti (`FieldTheory/RatFunc`, `FunctionField/ConstantField`,
`FunctionField/ConstantExtension`) and openai/math: TauCeti treats algebraic constant extensions
only, and nothing compares `k₀(t)` with `K(t)` for transcendental `K/k₀`.

Proof: from `exists_algEquiv_ratFunc` and `mem_range_of_isAlgebraic_of_algEquiv`. -/
theorem mem_range_of_isAlgebraic (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀] [Field T]
    [IsAlgClosed k₀] [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (x : T) (hx : IsAlgebraic T₀ x) : x ∈ (algebraMap T₀ T).range := by
  obtain ⟨e₀, e, he⟩ := exists_algEquiv_ratFunc k₀ K T₀ T hT₀ hT hgen
  exact mem_range_of_isAlgebraic_of_algEquiv e₀ e he hx

/-- **Standard result.** Every place of `k₀(t)/k₀` has exactly one place of `K(t)/K` above it, and
it is unramified, when `k₀` is algebraically closed. Here `T₀ ≅ k₀(t)`, `T ≅ K(t)` and `T` is
generated over `K` by `T₀`, so that `T₀ = k₀(s) ⊆ K(s) = T` for a suitable generator `s`.

By H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Thm. 1.2.2, the
places of `k₀(s)/k₀` are `P_{s-a}` (`a ∈ k₀`, as `k₀` is algebraically closed) and `P_∞`, and those
of `K(s)/K` are `P_{q(s)}` (`q` monic irreducible over `K`) and `P_∞`. The place `P_{s-a}`
(resp. `P_∞`) of `K(s)` restricts to `P_{s-a}` (resp. `P_∞`) of `k₀(s)` with the same order
function, since `s - a` (resp. `1/s`) is a uniformizer of both and the other irreducible factors
of a polynomial over `k₀` are units at it; it is the only place of `K(s)` where `s - a`
(resp. `1/s`) has order one.

Searched Mathlib, TauCeti and openai/math. TauCeti classifies the places of `k(X)`
(`TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible`, transported to `Place` by
`Place.tauCetiEquiv`) and treats algebraic constant extensions
(`TauCeti.Place.restrict_ratFunc_eq_infty_iff`), but not this restriction.

Proof: from `exists_algEquiv_ratFunc` and `existsUnique_place_above_of_algEquiv`. -/
theorem existsUnique_place_above (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀] [Field T]
    [IsAlgClosed k₀] [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (P₀ : Place k₀ T₀) :
    ∃! P : Place K T, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x := by
  obtain ⟨e₀, e, he⟩ := exists_algEquiv_ratFunc k₀ K T₀ T hT₀ hT hgen
  exact existsUnique_place_above_of_algEquiv e₀ e he P₀

/-- **Standard result.** A place of `K(t)/K` restricts to `k₀(t)` either trivially or as a place of
`k₀(t)/k₀` with the same order function, when `k₀` is algebraically closed. Here `T₀ ≅ k₀(t)`,
`T ≅ K(t)` and `T` is generated over `K` by `T₀`, so that `T₀ = k₀(s) ⊆ K(s) = T` for a suitable
generator `s`.

By H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Thm. 1.2.2, a place
of `K(s)/K` is `P_∞` or `P_{q(s)}` for a monic irreducible `q` over `K`. `P_∞` restricts to the
place `P_∞` of `k₀(s)`. Every nonzero polynomial over `k₀` is a product of a constant and factors
`s - a` with `a ∈ k₀`; so `P_{q(s)}` restricts to the place `P_{s-a}` of `k₀(s)` if `q = s - a`
with `a ∈ k₀`, and to the trivial valuation otherwise. In each case the uniformizer `s - a`
(resp. `1/s`) of the restriction has order one.

Searched Mathlib, TauCeti and openai/math, as for `existsUnique_place_above`.

Proof: from `exists_algEquiv_ratFunc` and `restrict_trivial_or_place_of_algEquiv`. -/
theorem restrict_trivial_or_place (k₀ K T₀ T : Type) [Field k₀] [Field K] [Field T₀] [Field T]
    [IsAlgClosed k₀] [Algebra k₀ K] [Algebra k₀ T₀] [Algebra K T] [Algebra T₀ T] [Algebra k₀ T]
    [IsScalarTower k₀ T₀ T] [IsScalarTower k₀ K T]
    (hT₀ : Nonempty (T₀ ≃ₐ[k₀] RatFunc k₀)) (hT : Nonempty (T ≃ₐ[K] RatFunc K))
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap T₀ T)) = ⊤)
    (P : Place K T) :
    (∀ x : T₀, x ≠ 0 → P.ord (algebraMap T₀ T x) = 0) ∨
      ∃ P₀ : Place k₀ T₀, ∀ x : T₀, P.ord (algebraMap T₀ T x) = P₀.ord x := by
  obtain ⟨e₀, e, he⟩ := exists_algEquiv_ratFunc k₀ K T₀ T hT₀ hT hgen
  exact restrict_trivial_or_place_of_algEquiv e₀ e he P

end SectionConjecture.Standard.RatFuncConstantExtension
