import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.ReducedCurvePicZero
import SectionConjecture.Standard.NormalModelBaseChange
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
  the components extends to the model;
* N6 `NormalModel.exists_normalization`: the normalizations of the components of a reduced
  special fibre are smooth projective curves with function fields `κ(v)`;
* N7 `NormalModel.isIntegral_stalkwiseNormal_baseChange`: the base change of a normal model with
  reduced special fibre along a finite extension with separable residue extension is normal;
* N8 `NormalModel.connectedSpace_fibre`: the special fibre is connected of dimension `1`.

Together N1 and N5a say that, over a henselian discrete valuation ring, normal models correspond
to finite nonempty sets of divisorial valuations (J. Rüth, *Models of curves and valuations*, PhD
thesis, Ulm, 2014, Chapter 3).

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
    (hκ : letI := FundamentalInequality.residueAlgebra hv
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
Exercise 3.4; Rüth, op. cit., Chapter 3. If `ι` is empty, take any normal model: the
normalization of the closure of `X ⊆ ℙⁿ_K` in `ℙⁿ_O`, which is finite since `O` is excellent. -/
theorem NormalModel.exists_join [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {ι : Type} [Finite ι] (𝒳 : ι → X.NormalModel O)
    (v : ι → ValuationSubring F) (ξ : ∀ i, (𝒳 i).sch.left)
    (h : ∀ i, (𝒳 i).IsComponentValuation η (v i) (ξ i)) :
    ∃ (𝒴 : X.NormalModel O) (ζ : ι → 𝒴.sch.left), ∀ i, 𝒴.IsComponentValuation η (v i) (ζ i) := by
  sorry

/-- **Standard result.** (N1b of the split of S1, #1977.) Let `O` be a henselian discrete
valuation ring of a field `K` of characteristic `0`, `X` a smooth projective curve over `K` with
function field `F`, `𝒳` a normal
model of `X` over `O`, and `s` a nonempty finite set of valuations of components of the special
fibre of `𝒳`. Then there is a normal model `𝒴` of `X` whose special fibre has exactly the
components with valuations in `s`: every `v ∈ s` is the valuation of a component of `𝒴`, and
every component of `𝒴` has its valuation in `s`.

Proof in the literature: J. Rüth, op. cit., Chapter 3, Proposition 3.16. As `O` is henselian,
every component with valuation in `s` contains a smooth closed point of the special fibre that
lifts to a section; their images form a horizontal effective divisor `H` that meets every
component with valuation in `s` and no other component. Let `𝒴 = Proj ⊕_n H⁰(𝒳, 𝒪(nH))`. The
graded algebra is finitely generated, `𝒴` is normal and projective, and `𝒳 → 𝒴` contracts exactly
the components that `H` does not meet: Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
Oxford, 2002, §8.3.3, Proposition 3.30 and Theorem 3.36; S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer, 1990, §6.7, Theorem 4. Where Liu assumes `𝒳` regular, first pass to a
desingularization, which exists since `O` is excellent (`K` has characteristic `0`; J. Lipman,
*Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978)).

Henselianity is needed. In the example of Bosch–Lütkebohmert–Raynaud, op. cit., §6.7, blow up a
special point of an elliptic scheme and keep only the valuation of the exceptional component: a
normal model with that single component would contract the strict transform, which Rüth, op.
cit., Lemma 3.8, forbids (Remark 3.17 there).

This needs further decomposition. -/
theorem NormalModel.exists_contract [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (s : Finset (ValuationSubring F)) (hs : s.Nonempty)
    (h : ∀ v ∈ s, ∃ ξ, 𝒳.IsComponentValuation η v ξ) :
    ∃ 𝒴 : X.NormalModel O, (∀ v ∈ s, ∃ ζ, 𝒴.IsComponentValuation η v ζ) ∧
      ∀ ζ, 𝒴.IsComponentPoint ζ → ∃ v ∈ s, 𝒴.IsComponentValuation η v ζ := by
  sorry

/-- **Standard result.** (N1r of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, and `𝒳` a
normal model of `X` over `O` such that every component of the special fibre has a valuation `v`
with ramification index `1` over `O`: every value of `v` on `F^×` is a value on `K^×`. If the
residue field of `O` is perfect, then the special fibre `𝒳 ×_O κ` is reduced, along every
`φ : O → κ` to a field with `ker φ` the maximal ideal.

Proof in the literature. At the generic point `ξ` of a component, `𝒪_{𝒳,ξ} = v` and a uniformizer
of `O` is a uniformizer of `v`, so the special fibre is reduced at `ξ` (`R₀`). `𝒳` is normal,
hence `S₂`, and the special fibre is a Cartier divisor in it, so it is `S₁` and has no embedded
points (the quotient of an `S₂` local ring by a nonzerodivisor is `S₁`). Reduced is `R₀` and
`S₁`: The Stacks Project, Lemma 10.157.3 (Tag 031R). Over the perfect field `κ(O)`, reduced
schemes of finite type are geometrically reduced, so `𝒳 ×_O κ` is reduced as well.
(roed-math, #1977: N1b's model has a reduced special fibre when all valuations have `e = 1`.) -/
theorem NormalModel.isReduced_specialFibre [IsDiscreteValuationRing O]
    [PerfectField (ResidueField O)] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {κ : Type} [Field κ] (φ : O →+* κ) (hφ : RingHom.ker φ = maximalIdeal O) :
    IsReduced (𝒳.fibre φ).X := by
  sorry

/-- **Standard result.** (N5a of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, `𝒳` a normal
model of `X` over `O`, and `τ` an automorphism of `X`, acting on `F` by `τ_F`, that permutes the
valuations of the components of the special fibre of `𝒳`. Then `τ` extends to an automorphism
of `𝒳` over `O`.

Proof in the literature. Let `𝒳'` be `𝒳` with generic fibre identified with `X` through `τ`. Its
component valuations are the `τ_F`-images of those of `𝒳`, so the same set. A normal model is
determined by the valuations of its components (Rüth, op. cit., Chapter 3, Proposition 3.9), so
the identity of `X` extends to an isomorphism `𝒳 → 𝒳'`. Arguing directly with the normalization
`𝒵` of the closure of the graph, one first shows that the projections `𝒵 → 𝒳`, `𝒵 → 𝒳'` are
finite: they are proper, and quasi-finite as no component of the special fibre of `𝒵` is
contracted, both models having the same component valuations. Then they are finite and
birational onto normal schemes, hence isomorphisms: Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Oxford, 2002, §4.4, Corollary 4.3, and §8.3, Proposition 3.4. -/
theorem NormalModel.exists_extend_aut [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (τ : Aut X.toOver) (τF : F ≃ₐ[K] F)
    (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η)
    (hV : ∀ v ξ, 𝒳.IsComponentValuation η v ξ →
      ∃ ξ', 𝒳.IsComponentValuation η (v.comap (τF : F →+* F)) ξ') :
    ∃ T : Aut 𝒳.sch, (genericFibre O).map T.hom ≫ 𝒳.generic.hom = 𝒳.generic.hom ≫ τ.hom := by
  sorry

/-- **Standard result.** (N6 of the split of S1, #1977.) Let `O` be a discrete valuation ring with
algebraically closed residue field `κ`, `X` a smooth projective curve over its fraction field `K`
with function field `F`, and `𝒳` a normal model of `X` over `O` with reduced special fibre `𝒳_s`.
Then the normalizations `ν_v : C_v → 𝒳_s` of the components of `𝒳_s` are smooth projective
curves over `κ` (`ReducedCurve.IsNormalization`), indexed by the valuations `v` of the components,
and the function field of `C_v` is `κ(v)`.

Proof in the literature. The component with generic point `ξ` is an integral curve over `κ`
with function field `κ(ξ) = κ(v)`, as `𝒪_{𝒳,ξ} = v`. Its normalization is finite over it
(R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, I, Theorem 3.9A), regular of
dimension `1` and proper, hence smooth as `κ` is perfect, and projective (ibid., III,
Exercise 5.8). The map `⊔ C_v → 𝒳_s` is an isomorphism over the dense open set of regular points
of `𝒳_s` that lie on only one component.

This needs further decomposition. -/
theorem NormalModel.exists_normalization [IsDiscreteValuationRing O]
    [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) (hF : IsCurveFunctionField K F)
    (hred : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X) :
    ∃ (V : Type) (_ : Fintype V) (C : V → SmoothProjCurve (ResidueField O))
      (ν : ∀ v, (C v).toSFT ⟶ 𝒳.fibre (algebraMap O (ResidueField O)))
      (val : V → ValuationSubring F) (hval : ∀ v, (val v).comap (algebraMap K F) = O),
      ReducedCurve.IsNormalization ν ∧ Function.Injective val ∧
      (∀ v, ∃ ζ, 𝒳.IsComponentValuation η (val v) ζ ∧
        ∃ y, ((ν v).hom ≫ pullback.fst _ _).base y = ζ) ∧
      (∀ ζ, 𝒳.IsComponentPoint ζ → ∃ v, 𝒳.IsComponentValuation η (val v) ζ) ∧
      ∀ v, ∃ ηv : (letI := FundamentalInequality.residueAlgebra (hval v);
          SAV.spec (ResidueField O) (ResidueField (val v)) ⟶ (C v).toOver),
        Flat ηv.left ∧ Mono ηv.left := by
  sorry

/-- **Standard result.** (N7 of the split of S1, #1977.) Let `O` be a henselian discrete
valuation ring of a field `K` of characteristic `0`, `X` a smooth projective curve over `K` with
function field `F`, and `𝒳` a normal model of `X` over `O` all of whose components have
ramification index `1` (as in `NormalModel.isReduced_specialFibre`). Let `K'/K` be finite and
`O' ⊆ K'` a discrete valuation ring over `O` with separable residue extension. Then
`𝒳' = 𝒳 ⊗_O O'` is integral and normal.

Proof here, with the uniformizer `ϖ` of `O'`, so for ramified `O'/O` as well: `𝒳'` is flat over
`O'`, its generic fibre is the smooth curve `X_{K'}`, and its special fibre is `𝒳_s ⊗_κ κ'`,
reduced as `𝒳_s` is (`NormalModel.isReduced_fibre_residueField`) and `κ'/κ` is separable. A flat
scheme over a discrete valuation ring with these fibres is integral and normal
(`isIntegral_stalkwiseNormal_of_flat_of_isReduced`).

Another proof in the literature: Serre's criterion, `R₁` and `S₂` (The Stacks Project,
Lemma 10.157.4, Tag 031S).
* `O'` is finite and free over `O`, as `O` is henselian and excellent, so `𝒳' → 𝒳` is finite flat,
  and `𝒳'` is flat over `O'` with integral generic fibre `X_{K'}`; so `𝒳'` is integral.
* `R₁`: the generic fibre is smooth. A point of codimension `1` on the special fibre lies over the
  generic point `ξ` of a component of `𝒳_s`, and its local ring is a localization of
  `v ⊗_O O'`, where `v = 𝒪_{𝒳,ξ}`. A uniformizer of `O` is one of `v` (`e = 1`), and
  `κ(v) ⊗_{κ(O)} κ(O')` is reduced (separable residue extension), so `v ⊗_O O'` is a finite
  product of discrete valuation rings.
* `S₂`: `𝒳` is `S₂`, and `𝒳' → 𝒳` is flat with fibres the spectra of quotients of the
  Cohen–Macaulay ring `O'/𝔪_O O'`; so `𝒳'` is `S₂` (A. Grothendieck, J. Dieudonné, EGA IV₂,
  Proposition 6.4.1).

In the split of S1 this makes `𝒳 ⊗ O_{T'}` a normal model, for the extension of automorphisms
(roed-math, #1977). -/
theorem NormalModel.isIntegral_stalkwiseNormal_baseChange [CharZero K]
    [IsDiscreteValuationRing O] [HenselianLocalRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation η v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c))
    {K' : Type} [Field K'] [Algebra K K'] [FiniteDimensional K K'] {O' : ValuationSubring K'}
    [IsDiscreteValuationRing O'] (hO' : O'.comap (algebraMap K K') = O)
    (hsep : letI := FundamentalInequality.residueAlgebra hO';
      Algebra.IsSeparable (ResidueField O) (ResidueField O')) :
    IsIntegral (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
      OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
        (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) := by
  let := FundamentalInequality.residueAlgebra hO'
  have := FundamentalInequality.finiteDimensional hO'
  set φ := FundamentalInequality.toMap hO'
  set g := Spec.map (CommRingCat.ofHom φ)
  -- the generic fibre of `𝒳 ⊗_O O'` is `X_{K'}`
  have hK : Spec.map (CommRingCat.ofHom (algebraMap O' K')) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O K)) := by
    simp only [g, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let eK := pullbackLeftPullbackSndIso 𝒳.sch.hom g _ ≪≫ pullback.congrHom rfl hK ≪≫
    (pullbackLeftPullbackSndIso 𝒳.sch.hom _ _).symm ≪≫
    (Over.forget _).mapIso ((baseChangeOver K K').mapIso 𝒳.generic) ≪≫
    Iso.refl (X.baseChangeCurve K').toOver.left
  have := (X.baseChangeCurve K').geometricallyIntegral
  have : IsIntegral (X.baseChangeCurve K').toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChangeCurve K').toOver.hom
  have : OAI.NumericalDimensionOne.StalkwiseNormal (X.baseChangeCurve K').toOver.left :=
    ⟨SmoothProjCurve.isIntegrallyClosed_stalk (X.baseChangeCurve K')⟩
  -- the special fibre of `𝒳 ⊗_O O'` is `𝒳_s ⊗_κ κ'`
  have hκ : Spec.map (CommRingCat.ofHom (residue O')) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField O'))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))) := by
    simp only [g, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hred := NormalModel.isReduced_fibre_residueField 𝒳 η hη he
  have : IsReduced (pullback 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))) := hred
  have : GeometricallyReduced
      (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField O')))) :=
    geometricallyReduced_Spec_map_of_isSeparable
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField O')))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsLocallyNoetherian (pullback 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  let eκ := pullbackLeftPullbackSndIso 𝒳.sch.hom g _ ≪≫ pullback.congrHom rfl hκ ≪≫
    (pullbackLeftPullbackSndIso 𝒳.sch.hom _ _).symm
  exact isIntegral_stalkwiseNormal_of_flat_of_isReduced K' (pullback.snd 𝒳.sch.hom g)
    (@isIntegral_of_isOpenImmersion _ _ eK.hom _ _ ⟨eK.inv (Nonempty.some inferInstance)⟩)
    (stalkwiseNormal_of_isOpenImmersion eK.hom)
    (isReduced_of_isOpenImmersion eκ.hom)

/-- **Standard result.** (N8 of the split of S1, #1977.) Let `O` be a discrete valuation ring and
`𝒳` a normal model of a smooth projective curve over its fraction field. Then the special fibre
`𝒳 ×_O κ`, along any `φ : O → κ` to a field with `ker φ` the maximal ideal, is connected and of
dimension `1`.

Proof in the literature.
* `Γ(𝒳, 𝒪_𝒳)` is finite over `O` and normal, with fraction field `Γ(X, 𝒪_X) = K` (`X` is
  geometrically integral), so it is `O`. By Zariski's connectedness theorem the fibres of `𝒳 → O`
  are geometrically connected: R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, III,
  Corollary 11.3; A. Grothendieck, J. Dieudonné, EGA III₁, Corollaire 4.3.2 and Proposition 4.3.4.
* `𝒳` is integral and flat over `O` with generic fibre of dimension `1`, so the special fibre is
  nonempty and equidimensional of dimension `1` (Q. Liu, *Algebraic Geometry and Arithmetic
  Curves*, Oxford, 2002, §4.4, Proposition 4.16), and dimension does not change under extension of
  the base field (ibid., §2.5, Proposition 5.38). -/
theorem NormalModel.connectedSpace_fibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    {κ : Type} [Field κ] (φ : O →+* κ) (hφ : RingHom.ker φ = maximalIdeal O) :
    ConnectedSpace (𝒳.fibre φ).X ∧ topologicalKrullDim (𝒳.fibre φ).X = 1 := by
  sorry

end SectionConjecture.SmoothProjCurve
