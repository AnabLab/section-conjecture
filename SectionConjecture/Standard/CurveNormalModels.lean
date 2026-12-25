import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# Existence and functoriality of normal models of curves (N1, N5a of the split of S1)

The split of S1 (#1977) by normal models: the good model of `J_E` is `Pic⁰` of a normal model of
`D` whose special fibre has exactly the components given by the valuations `w_i` of positive
genus. This file states the existence of such models, in three steps with their own arguments,
and the extension of automorphisms to them:

* N1a `exists_normalModel_isComponentValuation`: one divisorial valuation is the valuation of a
  component of the special fibre of some normal model;
* N1j `NormalModel.exists_join`: finitely many components of normal models are components of a
  single normal model;
* N1b `NormalModel.exists_contract`: the components outside a nonempty set can be contracted;
* N1r `NormalModel.isReduced_specialFibre`: if every component has ramification index `1`, the
  special fibre is reduced;
* N5a `NormalModel.exists_extend_aut`: an automorphism of `X` that permutes the valuations of
  the components extends to the model.

Together they say that normal models correspond to finite nonempty sets of divisorial
valuations (J. Rüth, *Models of curves and valuations*, PhD thesis, Ulm, 2014, Chapter 4).

Searched Mathlib, TauCeti and openai/math. TauCeti has bare models over a discrete valuation
ring (`Curves/StableReduction/Model`), the local model of a node and numerical types of special
fibres, but no normalization, blow-ups or contractions of models, and no comparison of models
with valuations; neither has Mathlib or openai/math.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- **Standard result.** (N1a of the split of S1, #1977.) Let `O` be a discrete valuation ring
of a field `K` of characteristic `0`, `X` a smooth projective curve over `K` with function field
`F` (through the flat monomorphism `η`), and `v` a valuation subring of `F` over `O` whose residue
field is a function field of one variable over the residue field of `O`. Then `v` is the
valuation of a component of the special fibre of some normal model of `X` over `O`.

Proof in the literature. Characteristic `0` makes `O` excellent, so normalizations are finite.
* Take any normal model: the normalization of the closure of `X ⊆ ℙⁿ_K` in `ℙⁿ_O`.
* The center of `v` is a point of the special fibre. If it is closed, blow it up and normalize;
  after finitely many steps the center is a generic point of the special fibre: S. Abhyankar,
  *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956), Proposition 3, for
  the regular case, after J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of
  Math. 107 (1978).
* Cheaper, avoiding resolution: choose `f ∈ F` whose residue in `κ(v)` is transcendental over
  `κ(O)`. The restriction of `v` to `K(f)` is the Gauss valuation of a disk, the valuation of the
  special fibre of a model `ℙ¹_O` in a suitable coordinate, and `v` is a component of the
  normalization of that `ℙ¹_O` in `F`: Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
  Oxford, 2002, §8.3, Lemma 3.10 and Proposition 3.13; Rüth, op. cit., §4.

This needs further decomposition. -/
theorem exists_normalModel_isComponentValuation [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (v : ValuationSubring F) (hv : v.comap (algebraMap K F) = O)
    (hκ : letI := residueAlgebraOfComap hv
      TauCeti.IsFunctionField (ResidueField O) (ResidueField v)) :
    ∃ (𝒳 : X.NormalModel O) (ξ : 𝒳.sch.left), 𝒳.IsComponentValuation η v ξ := by
  sorry

/-- **Standard result.** (N1j of the split of S1, #1977.) Let `O` be a discrete valuation ring
of a field `K` of characteristic `0` and `X` a smooth projective curve over `K` with function
field `F`. Given finitely many normal models `𝒳_i` of `X` over `O` and, for each `i`, the valuation
`v_i` of a component of the special fibre of `𝒳_i`, there is a normal model `𝒴` of `X` on which
every `v_i` is the valuation of a component of the special fibre.

Proof in the literature. Let `𝒴` be the normalization of the closure of the diagonal image of `X`
in the fibre product of the `𝒳_i` over `O`; it is finite over that closure since `O` is
excellent, and projective. The projection `𝒴 → 𝒳_i` is proper and birational and maps the center
`y_i` of `v_i` on `𝒴` to the generic point `ξ_i` of a component of the special fibre of `𝒳_i`. So
`𝒪_{𝒴,y_i}` dominates `𝒪_{𝒳_i,ξ_i} = v_i`, and is dominated by `v_i`, so it equals `v_i`. Then
`y_i` has codimension `1`, hence is the generic point of a component of the special fibre:
Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §8.3, Proposition 3.4 and
Exercise 3.4; Rüth, op. cit., §4. -/
theorem NormalModel.exists_join [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {ι : Type} [Finite ι] (𝒳 : ι → X.NormalModel O)
    (v : ι → ValuationSubring F) (ξ : ∀ i, (𝒳 i).sch.left)
    (h : ∀ i, (𝒳 i).IsComponentValuation η (v i) (ξ i)) :
    ∃ (𝒴 : X.NormalModel O) (ζ : ι → 𝒴.sch.left), ∀ i, 𝒴.IsComponentValuation η (v i) (ζ i) := by
  sorry

/-- **Standard result.** (N1b of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, `𝒳` a normal
model of `X` over `O`, and `s` a nonempty finite set of valuations of components of the special
fibre of `𝒳`. Then there is a normal model `𝒴` of `X` whose special fibre has exactly the
components with valuations in `s`: every `v ∈ s` is the valuation of a component of `𝒴`, and
every component of `𝒴` has its valuation in `s`.

Proof in the literature. Choose a horizontal effective divisor `H` on `𝒳` that meets every
component with valuation in `s` and no other component, and let
`𝒴 = Proj ⊕_n H⁰(𝒳, 𝒪(nH))`. The graded algebra is finitely generated, `𝒴` is normal and
projective, and `𝒳 → 𝒴` contracts exactly the components that `H` does not meet: Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §8.3.3, Proposition 3.30 and
Theorem 3.36; S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §6.7,
Theorem 4; Rüth, op. cit., §4. (Whether Liu needs `𝒳` regular is to be checked; if so, the
proof first passes to a desingularization.)

This needs further decomposition. -/
theorem NormalModel.exists_contract [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (s : Finset (ValuationSubring F)) (hs : s.Nonempty)
    (h : ∀ v ∈ s, ∃ ξ, 𝒳.IsComponentValuation η v ξ) :
    ∃ 𝒴 : X.NormalModel O, (∀ v ∈ s, ∃ ζ, 𝒴.IsComponentValuation η v ζ) ∧
      ∀ ζ, 𝒴.IsComponentPoint ζ → ∃ v ∈ s, 𝒴.IsComponentValuation η v ζ := by
  sorry

/-- **Standard result.** (N1r of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, and `𝒳` a
normal model of `X` over `O` such that every component of the special fibre has a valuation `v`
with ramification index `1` over `O`: every value of `v` on `F^×` is a value on `K^×`. Then the
special fibre `𝒳 ×_O κ(O)` is reduced.

Proof in the literature. At the generic point `ξ` of a component, `𝒪_{𝒳,ξ} = v` and a uniformizer
of `O` is a uniformizer of `v`, so the special fibre is reduced at `ξ` (`R₀`). `𝒳` is normal,
hence `S₂`, and the special fibre is a Cartier divisor in it, so it is `S₁` and has no embedded
points (the quotient of an `S₂` local ring by a nonzerodivisor is `S₁`). Reduced is `R₀` and
`S₁`: The Stacks Project, Lemma 10.157.3 (Tag 031R).
(roed-math, #1977: N1b's model has a reduced special fibre when all valuations have `e = 1`.) -/
theorem NormalModel.isReduced_specialFibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c)) :
    IsReduced ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap O (ResidueField O))))).obj 𝒳.sch).left := by
  sorry

/-- **Standard result.** (N5a of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, `𝒳` a normal
model of `X` over `O`, and `τ` an automorphism of `X`, acting on `F` by `τ_F`, that permutes the
valuations of the components of the special fibre of `𝒳`. Then `τ` extends to an automorphism
of `𝒳` over `O`.

Proof in the literature. Let `𝒳'` be `𝒳` with generic fibre identified with `X` through `τ`. Its
component valuations are the `τ_F`-images of those of `𝒳`, so the same set. A normal model is
determined by the valuations of its components: the identity of `X` extends to a morphism
`𝒳 → 𝒳'` because the normalization of the closure of its graph is finite and birational over
both, and an isomorphism in codimension `1` between normal schemes proper over `O`: Rüth,
op. cit., §4; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §8.3,
Proposition 3.4 and Corollary 4.4.3. -/
theorem NormalModel.exists_extend_aut [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (τ : Aut X.toOver) (τF : F ≃ₐ[K] F)
    (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η)
    (hV : ∀ v ξ, 𝒳.IsComponentValuation η v ξ →
      ∃ ξ', 𝒳.IsComponentValuation η (v.comap (τF : F →+* F)) ξ') :
    ∃ T : Aut 𝒳.sch, (genericFibre O).map T.hom ≫ 𝒳.generic.hom = 𝒳.generic.hom ≫ τ.hom := by
  sorry

end SectionConjecture.SmoothProjCurve
