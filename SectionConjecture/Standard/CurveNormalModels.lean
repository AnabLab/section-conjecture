import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.CurveNormalModelUniqueness
import SectionConjecture.Standard.CurveModel
import SectionConjecture.Standard.NormalModelRealize
import SectionConjecture.Standard.NormalModelReducedFibre
import SectionConjecture.Standard.NormalModelContract
import SectionConjecture.Standard.ReducedCurveNormalization
import SectionConjecture.Standard.ConnectedSpecialFibre
import SectionConjecture.Standard.SpecialFibreDimension
import SectionConjecture.PartI.KummerGenus
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.CurveNormalModelJoin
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

Proof. Choose `f ∈ v` whose residue in `κ(v)` is transcendental over `κ(O)`, and let `A` be the
integral closure of `O[f]` in `F`. The normalization of `ℙ¹_O` in `F` through `f` is a normal
model of `X` with `Spec A` as an open chart (`exists_normalModel_integralClosure`), and `v` is the
localization of `A` at its centre (`ValuationSubring.eq_localization_integralClosure`), so it is the
valuation of a component (`NormalModel.isComponentValuation_of_chart`). See Q. Liu, *Algebraic
Geometry and Arithmetic Curves*, Oxford, 2002, §8.3, Lemma 3.10 and Proposition 3.13; Rüth, op.
cit., §4. This avoids blow-ups and the resolution of singularities. -/
theorem exists_normalModel_isComponentValuation [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (v : ValuationSubring F) (hv : v.comap (algebraMap K F) = O)
    (hκ : letI := FundamentalInequality.residueAlgebra hv
      TauCeti.IsFunctionField (ResidueField O) (ResidueField v)) :
    ∃ (𝒳 : X.NormalModel O) (ξ : 𝒳.sch.left), 𝒳.IsComponentValuation η v ξ := by
  let _ : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K F := .of_algebraMap_eq fun _ => rfl
  let _ := FundamentalInequality.residueAlgebra hv
  obtain ⟨x, hx, -⟩ := hκ
  obtain ⟨⟨f, hfv⟩, rfl⟩ := residue_surjective x
  obtain ⟨hf, _, hA, hloc⟩ :=
    ValuationSubring.eq_localization_integralClosure hF v hv f hfv hx
  obtain ⟨𝒳, ι, _, hι⟩ := exists_normalModel_integralClosure (O := O) η hη hF f hf
  exact ⟨𝒳, 𝒳.isComponentValuation_of_chart η v hv
    (integralClosure (Algebra.adjoin O {f}) F).toSubring ι hι hA hloc⟩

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
normalization of the closure of `X ⊆ ℙⁿ_K` in `ℙⁿ_O`, which is finite since `O` is excellent.
Proof: from `NormalModel.exists_dominating` and `NormalModel.exists_isComponentValuation_of_hom`. -/
theorem NormalModel.exists_join [CharZero K] [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) {ι : Type} [Finite ι] (𝒳 : ι → X.NormalModel O)
    (v : ι → ValuationSubring F) (ξ : ∀ i, (𝒳 i).sch.left)
    (h : ∀ i, (𝒳 i).IsComponentValuation η (v i) (ξ i)) :
    ∃ (𝒴 : X.NormalModel O) (ζ : ι → 𝒴.sch.left), ∀ i, 𝒴.IsComponentValuation η (v i) (ζ i) := by
  obtain ⟨𝒴, p, hp⟩ := NormalModel.exists_dominating η hη hF 𝒳
  choose ζ hζ using fun i ↦
    NormalModel.exists_isComponentValuation_of_hom η hη.1 (p i) (hp i) (h i)
  exact ⟨𝒴, ζ, hζ⟩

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
*Néron Models*, Springer, 1990, §6.7.

Here it is proved from N1b.1–N1b.3 (`NormalModelContract.lean`). For each component with valuation
in `s`, N1b.1 gives a horizontal effective Cartier divisor that meets only this component; it need
not be a section, so neither smooth points of the special fibre nor a desingularization of `𝒳` are
needed. Let `H` be their sum, and `φ : 𝒳 → ℙ^m_O` the morphism of N1b.2, with `𝒳 ∖ H` over the
chart `x₀ ≠ 0`. On a component that meets `H`, `φ` is not constant: its generic point goes into the
chart, its point on `H` does not. A component that does not meet `H` maps into the affine chart, and
its image is proper over `O`, so it is a point. So the Stein factorization of `φ` (N1b.3) has
exactly the components with valuation in `s`.

Henselianity is needed. In the example of Bosch–Lütkebohmert–Raynaud, op. cit., §6.7, blow up a
special point of an elliptic scheme and keep only the valuation of the exceptional component: a
normal model with that single component would contract the strict transform, which Rüth, op.
cit., Lemma 3.8, forbids (Remark 3.17 there). -/
theorem NormalModel.exists_contract [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) (s : Finset (ValuationSubring F)) (hs : s.Nonempty)
    (h : ∀ v ∈ s, ∃ ξ, 𝒳.IsComponentValuation η v ξ) :
    ∃ 𝒴 : X.NormalModel O, (∀ v ∈ s, ∃ ζ, 𝒴.IsComponentValuation η v ζ) ∧
      ∀ ζ, 𝒴.IsComponentPoint ζ → ∃ v ∈ s, 𝒴.IsComponentValuation η v ζ := by
  classical
  -- the components with valuation in `s`
  let S : Set 𝒳.sch.left := {ζ | 𝒳.IsComponentPoint ζ ∧ ∃ v ∈ s, 𝒳.IsComponentValuation η v ζ}
  have hS : S.Finite := 𝒳.finite_setOf_isComponentPoint.subset fun ζ hζ => hζ.1
  have := hS.fintype
  choose I x hI hx hζx hne huniq using fun ζ : S => 𝒳.exists_horizontal_divisor ζ.1 ζ.2.1
  -- a component point in the support of `I ζ` would be the point `x ζ`
  have hsupp (ζ : S) (ζ') (h' : 𝒳.IsComponentPoint ζ') : ζ' ∉ (I ζ).support := by
    intro hmem
    have hζ' := (hx ζ ζ').mp ⟨hmem, h'.1⟩
    exact hne ζ (hζ' ▸ (h'.2 ζ.1 ζ.2.1.1 (hζ' ▸ hζx ζ)).symm)
  obtain ⟨ι, _, i₀, φ, hφ, hchart⟩ := 𝒳.exists_hom_of_horizontal_divisor
    (∏ ζ ∈ Finset.univ, I ζ)
    ((OAI.AlgebraicGeometry.IdealSheaf.isCartier_prod _ _).mpr fun ζ _ => hI ζ)
    fun ζ' h' hmem => by
      obtain ⟨ζ, -, hζ⟩ := (OAI.AlgebraicGeometry.IdealSheaf.mem_support_prod _ _ _).mp hmem
      exact hsupp ζ ζ' h' hζ
  have hchart' (y) : φ.base y ∈ PSpace.relChart (Spec (.of O)) i₀ ↔ ∀ ζ, y ∉ (I ζ).support := by
    rw [hchart, OAI.AlgebraicGeometry.IdealSheaf.mem_support_prod]
    simp
  -- `φ` is not constant on the components with valuation in `s`
  have hin (ζ) (hζ : ζ ∈ S) : ¬ IsClosed {φ.base ζ} := by
    intro hcl
    have h : φ.base (x ⟨ζ, hζ⟩) = φ.base ζ :=
      ((hζx ⟨ζ, hζ⟩).map φ.continuous).mem_closed hcl rfl
    refine (hchart' (x ⟨ζ, hζ⟩)).mp ?_ ⟨ζ, hζ⟩ ((hx _ _).mpr rfl).1
    rw [h]
    exact (hchart' ζ).mpr fun ζ' => hsupp ζ' ζ hζ.1
  -- `φ` is constant on the other components
  have hout (ζ) (hζ : 𝒳.IsComponentPoint ζ) (hnc : ¬ IsClosed {φ.base ζ}) : ζ ∈ S := by
    by_contra hnS
    refine hnc (isClosed_singleton_of_closure_subset prod.fst
      (PSpace.isAffineOpen_relChart (Spec (.of O)) i₀) ?_ ?_)
    · have : IsProper (φ ≫ prod.fst) := by
        rw [hφ]
        infer_instance
      have : IsProper φ := IsProper.of_comp φ prod.fst
      rw [← Set.image_singleton, φ.isClosedMap.closure_image_eq_of_continuous φ.continuous]
      rintro _ ⟨y, hy, rfl⟩
      refine (hchart' y).mpr fun ζ' hmem => hnS ?_
      have hζy : ζ ⤳ y := specializes_iff_mem_closure.mpr hy
      have hy₀ : 𝒳.sch.hom.base y = closedPoint O :=
        (hζy.map 𝒳.sch.hom.continuous).mem_closed (isClosed_singleton_closedPoint O) hζ.1
      have hyx := (hx ζ' y).mp ⟨hmem, hy₀⟩
      exact huniq ζ' ζ hζ (hyx ▸ hζy) ▸ ζ'.2
    · rw [← Scheme.Hom.comp_apply, hφ, show 𝒳.sch.hom ζ = closedPoint O from hζ.1]
      exact isClosed_singleton_closedPoint O
  obtain ⟨ξ₀, hξ₀⟩ := h _ hs.choose_spec
  obtain ⟨𝒴, c, -, h1, h2⟩ := 𝒳.exists_stein η hη prod.fst φ hφ
    ⟨ξ₀, hξ₀.1, hin ξ₀ ⟨hξ₀.1, _, hs.choose_spec, hξ₀⟩⟩
  refine ⟨𝒴, fun v hv => ?_, fun ζ' hζ' => ?_⟩
  · obtain ⟨ξ, hξ⟩ := h v hv
    exact ⟨_, h1 ξ hξ.1 (hin ξ ⟨hξ.1, v, hv, hξ⟩) v hξ⟩
  · obtain ⟨ζ, hζ, hnc, rfl⟩ := h2 ζ' hζ'
    obtain ⟨-, v, hv, hvζ⟩ := hout ζ hζ hnc
    exact ⟨v, hv, h1 ζ hζ hnc v hvζ⟩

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
    IsReduced (𝒳.fibre φ).X :=
  𝒳.isReduced_fibre_of_ramification_eq_one η he φ hφ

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
  -- `v ↦ τ_F⁻¹(v)` maps the finite set of component valuations injectively into itself.
  let S := {v : ValuationSubring F | ∃ ξ, 𝒳.IsComponentValuation η v ξ}
  let c : ValuationSubring F → ValuationSubring F := fun v => v.comap (τF : F →+* F)
  have hm : Set.MapsTo c S S := fun v ⟨ξ, hξ⟩ => hV v ξ hξ
  have hbij := ((𝒳.finite_setOf_isComponentValuation η).injOn_iff_bijOn_of_mapsTo hm).mp
    fun v _ w _ hvw => by
      ext x
      simpa [c] using SetLike.ext_iff.mp hvw (τF.symm x)
  obtain ⟨τ', hτ'⟩ : ∃ τ' : X.toOver ≅ X.toOver, τ'.hom = τ.hom :=
    ⟨⟨τ.hom, τ.inv, τ.hom_inv_id, τ.inv_hom_id⟩, rfl⟩
  rw [← hτ'] at hτ ⊢
  obtain ⟨e, he⟩ := exists_iso_of_isComponentValuation_iff 𝒳 (𝒳.twist τ') η hη hF fun v => by
    refine ⟨fun ⟨ξ, hξ⟩ => ?_, fun ⟨ζ, hζ⟩ => ?_⟩
    · obtain ⟨ξ', h'⟩ := hV v ξ hξ
      exact ⟨ξ', (isComponentValuation_twist_iff 𝒳 η τ' τF hτ v ξ').mpr h'⟩
    obtain ⟨w, hw, hwv⟩ :=
      hbij.surjOn ⟨ζ, (isComponentValuation_twist_iff 𝒳 η τ' τF hτ v ζ).mp hζ⟩
    have : w = v := by
      ext x
      simpa [c] using SetLike.ext_iff.mp hwv (τF.symm x)
    exact this ▸ hw
  obtain ⟨T, hT⟩ : ∃ T : 𝒳.sch ≅ 𝒳.sch, T.hom = e.hom := ⟨e, rfl⟩
  have he' : (genericFibre O).map T.hom ≫ 𝒳.generic.hom ≫ τ'.inv = 𝒳.generic.hom := hT ▸ he
  refine ⟨T, ?_⟩
  calc (genericFibre O).map T.hom ≫ 𝒳.generic.hom
      = ((genericFibre O).map T.hom ≫ 𝒳.generic.hom ≫ τ'.inv) ≫ τ'.hom := by simp
    _ = 𝒳.generic.hom ≫ τ'.hom := by rw [he']

/-- (N6 of the split of S1, #1977.) Let `O` be a discrete valuation ring with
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

Here it is proved from N6.1 and N6.2 (`NormalModelComponents.lean`), which give the valuations `v`
of the components and that `κ(v)` is a function field of one variable over `κ`, the existence of a
smooth projective curve `C_v` with function field `κ(v)`
(`IsCurveFunctionField.exists_smoothProjCurve_of_perfectField`), and N6.3
(`ReducedCurve.exists_isNormalization`), which says that the `C_v` are the normalizations of the
components of `𝒳_s`. -/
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
  classical
  let V := {ξ // 𝒳.IsComponentPoint ξ}
  have : Finite V := 𝒳.finite_setOf_isComponentPoint.to_subtype
  have := Fintype.ofFinite V
  choose val hval hcomp using fun v : V => 𝒳.exists_isComponentValuation η hη v.1 v.2
  let _ (v : V) : Algebra (ResidueField O) (ResidueField (val v)) :=
    FundamentalInequality.residueAlgebra (hval v)
  have hL (v : V) : TauCeti.IsFunctionField (ResidueField O) (ResidueField (val v)) :=
    𝒳.isFunctionField_residueField η hη (hval v) (hcomp v)
  choose C ηC hηC using fun v =>
    (KummerGenus.isCurveFunctionField (hL v)).exists_smoothProjCurve_of_perfectField
  choose y hyπ hymono hy using fun v => 𝒳.exists_hom_fibre η (hval v) (hcomp v)
  -- the special fibre as a closed subspace of `𝒳`
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O)))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have hi₀ (z) : 𝒳.sch.hom.base (i.base z) = closedPoint O := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (congrArg _ (Subsingleton.elim _ (closedPoint (ResidueField O)))).trans
      (comap_closedPoint (residue O))
  have hinj : Function.Injective fun v => (y v).base (closedPoint (ResidueField (val v))) :=
    fun v w h => Subtype.ext ((hy v).symm.trans ((congrArg i.base h).trans (hy w)))
  have : IsProper 𝒳.toSFT.π := inferInstanceAs (IsProper 𝒳.sch.hom)
  have hproper : IsProper (𝒳.fibre (algebraMap O (ResidueField O))).π :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  obtain ⟨ν, hν, hνy⟩ := ReducedCurve.exists_isNormalization (fun v => ResidueField (val v)) hL y
    hyπ hymono hinj
    (fun v z hz => hi.isClosedEmbedding.injective <| ((v.2.2 (i.base z) (hi₀ z)
      (hy v ▸ hz.map i.continuous)).trans (hy v).symm))
    (fun z => by
      obtain ⟨ξ, hξ, hξz⟩ := 𝒳.exists_isComponentPoint_specializes (i.base z) (hi₀ z)
      refine ⟨⟨ξ, hξ⟩, hi.isClosedEmbedding.isInducing.specializes_iff.mp ?_⟩
      exact (hy ⟨ξ, hξ⟩).symm ▸ hξz)
    C ηC hηC
  refine ⟨V, inferInstance, C, ν, val, hval, hν, fun v w hvw => ?_, fun v => ?_, fun ζ hζ => ?_,
    fun v => ⟨ηC v, hηC v⟩⟩
  · exact Subtype.ext (𝒳.eq_of_isComponentValuation η (hval v) (hcomp v) (hvw ▸ hcomp w))
  · refine ⟨v.1, hcomp v, (ηC v).left.base (closedPoint (ResidueField (val v))), ?_⟩
    exact (congrArg i.base (congrArg
      (fun f => f.base (closedPoint (ResidueField (val v)))) (hνy v))).trans (hy v)
  · exact ⟨⟨ζ, hζ⟩, hcomp ⟨ζ, hζ⟩⟩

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
  the base field (ibid., §2.5, Proposition 5.38).

Proof: `Standard.isIso_appTop_of_genericFibre` and `Standard.connectedSpace_fibre_of_isIso_appTop`
for the connectedness, `Standard.topologicalKrullDim_specialFibre_eq_one` for the dimension. The
normality of `𝒳` is not needed. -/
theorem NormalModel.connectedSpace_fibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    {κ : Type} [Field κ] (φ : O →+* κ) (hφ : RingHom.ker φ = maximalIdeal O) :
    ConnectedSpace (𝒳.fibre φ).X ∧ topologicalKrullDim (𝒳.fibre φ).X = 1 := by
  let : Algebra O κ := φ.toAlgebra
  let q := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let e : pullback 𝒳.sch.hom q ≅ X.toOver.left := (Over.forget _).mapIso 𝒳.generic
  have he : IsPullback e.hom (pullback.snd 𝒳.sch.hom q) X.toOver.hom (𝟙 _) :=
    .of_horiz_isIso ⟨(Over.w 𝒳.generic.hom).trans (Category.comp_id _).symm⟩
  have : GeometricallyIntegral (pullback.snd 𝒳.sch.hom q) :=
    MorphismProperty.of_isPullback he X.geometricallyIntegral
  have : GeometricallyConnected (pullback.snd 𝒳.sch.hom q) := by
    refine ⟨fun k _ y Z p r h ↦ ?_⟩
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y p r h
    infer_instance
  have hdim : topologicalKrullDim (pullback 𝒳.sch.hom q : Scheme) = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans X.dim_eq_one
  have := Standard.isIso_appTop_of_genericFibre (K := K) 𝒳.sch.hom
  exact ⟨Standard.connectedSpace_fibre_of_isIso_appTop 𝒳.sch.hom (κ := κ) hφ,
    Standard.topologicalKrullDim_specialFibre_eq_one (κ := κ) (K := K) hφ 𝒳.sch.hom hdim⟩

end SectionConjecture.SmoothProjCurve
