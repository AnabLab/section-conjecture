import SectionConjecture.Standard.CompactTypeAction
import SectionConjecture.Standard.CurveNormalModels
import SectionConjecture.Standard.RelativePicGluing
import SectionConjecture.Standard.ProperOfSpecialFibre
import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.AbelianVarieties.GoodReductionHom
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# Compact-type reduction over a strictly henselian base (the steps of #2313)

This file splits `Standard.exists_goodModel_specialFibre_splitting_of_strictHenselian` (#2313),
the main step of S1 of Lemma 4.1 (#1977), along the five steps of its proof. Here the base is a
henselian discrete valuation ring `O` of a field `K` of characteristic `0` with algebraically
closed residue field `κ`.

`SmoothProjCurve.exists_goodModel_splitting_of_valuations` is the core: let `X` be a curve over `K`
of genus `g ≥ 2` with function field `F`. Let `v_i` be distinct valuations of `F` over `O` with
ramification index `1`, whose residue fields are function fields of positive genus over `κ`, with
`Σ_i g(κ(v_i)) = g`. Then the Jacobian of `X` has a good model `𝒜` over `O`, with homomorphisms
`φ_i : 𝒜_κ → J(C_i)` and `ψ_i : J(C_i) → 𝒜_κ` such that `Σ_i ψ_i φ_i = 1`. Here `C_i` is the curve
over `κ` with function field `κ(v_i)`. Endomorphisms that are sums of automorphisms acting
trivially on `κ(v_i)` act on the `i`-th factor by their number.

The proof runs as follows.
* Step 2: there is a normal model `𝒳` whose components are exactly the `v_i`
  (`NormalModel.exists_isComponentValuation_iff`, from N1a, N1j and N1b).
* Its special fibre is reduced (N1r), connected of dimension `1` (N8), with normalizations
  `C_i → 𝒳_κ` (N6, `NormalModel.exists_normalization_of_components`).
* `𝒳` has a section (`NormalModel.exists_section`).
* Step 4, first half: `h¹(𝒳_κ) = g = Σ_i h¹(C_i)` (N4, N9, N10).
* Step 3: P1′ (`RelPic.exists_representsZero_of_h1_eq`) represents the relative `Pic⁰` of `𝒳` by a
  group scheme `𝒥`. It is smooth with geometrically connected fibres (goals of #1937).
* Step 4, second half: on the special fibre, #2231 (`ReducedCurve.exists_picZero_splitting`) gives
  `φ_i`, `ψ_i`. They make the special fibre of `𝒥` proper (`AGp.isProper_of_sum_eq_id`), so `𝒥` is
  proper (N3).
* `𝒥` is a good model of the Jacobian (`NormalModel.exists_goodModel_of_representsZero`).
* Step 5 is `NormalModel.action_specialFibre`. It returns the comparisons of `𝒜` with `𝒥` and of
  the special fibres together with the action law, as they have to be chosen compatibly with the
  Picard families. It needs the two steps that the docstring of #2313 missed:
  `NormalModel.exists_isComponentValuation_of_genus_pos` (automorphisms permute the components)
  and the description of `τ_*` as the normalized pullback along `τ⁻¹`, which is part of step 5.
  It is split along its outline: `NormalModel.exists_comparisons` and
  `NormalModel.exists_reducesTo` here, the other pieces in `Standard/CompactTypeAction.lean`.

The goal divides here because each glue lemma is a separate argument about normal models, Picard
schemes or monoid objects. The main difficulty stays in the goals of #2175 and #1937, in #2231,
and in step 5 (`NormalModel.action_specialFibre`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard

/-- Composition distributes over finite products in a commutative monoid object. -/
theorem comp_finsetProd_monObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y M : C} [MonObj M] [IsCommMonObj M] {I : Type*} (s : Finset I)
    (u : Y ⟶ X) (v : I → (X ⟶ M)) : u ≫ ∏ i ∈ s, v i = ∏ i ∈ s, (u ≫ v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.comp_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]

/-- A monoid morphism commutes with finite products of morphisms into its source. -/
theorem finsetProd_comp_monObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X M N : C} [MonObj M] [IsCommMonObj M] [MonObj N] [IsCommMonObj N]
    {I : Type*} (s : Finset I) (v : I → (X ⟶ M)) (u : M ⟶ N) [IsMonHom u] :
    (∏ i ∈ s, v i) ≫ u = ∏ i ∈ s, (v i ≫ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.one_comp]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.mul_comp, ih]

/-- Conjugating a splitting `Σ_i ψ_i φ_i = 1` by an isomorphism of commutative monoid objects. -/
theorem finsetProd_conj_eq_id {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y : C} [MonObj X] [IsCommMonObj X] [MonObj Y] [IsCommMonObj Y]
    {I : Type*} [Fintype I] {Z : I → C} (θ : X ≅ Y) [IsMonHom θ.hom] (φ : ∀ i, Y ⟶ Z i)
    (ψ : ∀ i, Z i ⟶ Y) (h : ∏ i, (φ i ≫ ψ i) = 𝟙 Y) :
    ∏ i, ((θ.hom ≫ φ i) ≫ ψ i ≫ θ.inv) = 𝟙 X := by
  calc ∏ i, ((θ.hom ≫ φ i) ≫ ψ i ≫ θ.inv) = θ.hom ≫ (∏ i, (φ i ≫ ψ i)) ≫ θ.inv := by
        rw [finsetProd_comp_monObj, comp_finsetProd_monObj]
        exact Finset.prod_congr rfl fun i _ => by simp only [Category.assoc]
    _ = 𝟙 X := by rw [h, Category.id_comp, Iso.hom_inv_id]

/-- Conjugating `Ν φ = φ^m` and `ψ Ν = ψ^m` by an isomorphism of monoid objects. -/
theorem conj_pow_of_comm {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y M N : C} [MonObj X] [MonObj Y] [MonObj M] (θ : X ≅ Y) [IsMonHom θ.hom] {F : X ⟶ X}
    {FT : Y ⟶ Y} (hc : F ≫ θ.hom = θ.hom ≫ FT) (φ : Y ⟶ M) (ψ : N ⟶ Y) (m : ℕ)
    (h1 : FT ≫ φ = φ ^ m) (h2 : ψ ≫ FT = ψ ^ m) :
    F ≫ θ.hom ≫ φ = (θ.hom ≫ φ) ^ m ∧ (ψ ≫ θ.inv) ≫ F = (ψ ≫ θ.inv) ^ m := by
  have hc' : θ.inv ≫ F = FT ≫ θ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  constructor
  · rw [← Category.assoc, hc, Category.assoc, h1, MonObj.comp_pow]
  · rw [Category.assoc, hc', ← Category.assoc, h2, MonObj.pow_comp]

end SectionConjecture.Standard

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H : AGp S}

/-- Finite sums of homomorphisms become products of morphisms of monoid objects. -/
theorem asOver_sum {I : Type*} (s : Finset I) (f : I → (G ⟶ H)) :
    (∑ i ∈ s, f i).asOver = ∏ i ∈ s, (f i).asOver := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    simpa using asOver_add (0 : G ⟶ H) 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, asOver_add, ih]

/-- Multiples of a homomorphism become powers of a morphism of monoid objects. -/
theorem asOver_nsmul (f : G ⟶ H) (n : ℕ) : (n • f).asOver = f.asOver ^ n := by
  have h := asOver_sum (Finset.range n) fun _ => f
  rwa [Finset.sum_const, Finset.card_range, Finset.prod_const, Finset.card_range] at h

/-- **A direct factor of a product of proper group schemes is proper.** Over a field, let
`φ_v : D → D_v` and `ψ_v : D_v → D` satisfy `Σ_v ψ_v φ_v = 1`, with every `D_v` proper. Then `D`
is proper.

`(φ_v)_v : D → ∏_v D_v` has the left inverse `Σ_v ψ_v ∘ pr_v`, so it is a section of a separated
morphism, hence a closed immersion (The Stacks Project, Lemma 26.21.11, Tag 01KU), and `∏_v D_v`
is proper. In the split of S1 (#2313) this makes the special fibre of the relative `Pic⁰` proper,
for `Standard.isProper_of_isProper_specialFibre`. -/
theorem isProper_of_sum_eq_id {κ : Type} [Field κ] {V : Type} [Fintype V] {D : AGp (Sp κ)}
    {Dv : V → AGp (Sp κ)} (φ : ∀ v, D ⟶ Dv v) (ψ : ∀ v, Dv v ⟶ D)
    (h : ∑ v, φ v ≫ ψ v = 𝟙 D) (hp : ∀ v, IsProper (Dv v).alg.π) : IsProper D.alg.π := by
  sorry

end OAI.NumberTheory.Transcendence.AGp

namespace SectionConjecture.RelPic

/-- **The special fibre of a representation of the relative `Pic⁰`.** If `𝒥` with `P` represents
the rigidified relative `Pic⁰` of `𝒳` over a local ring `R`, then the base change of `𝒥` to the
residue field represents the rigidified `Pic⁰` of the special fibre, along the base change of the
section (`RelPic.RepresentsZero.baseChange`, with openai/math's cartesian squares `SFT.cart` and
`AGp.cart`). -/
theorem RepresentsZero.exists_specialFibre {R : Type} [CommRing R] [IsLocalRing R]
    {𝒳 : SFT (Spec (.of R))} {s : SFT.base _ ⟶ 𝒳} {𝒥 : AGp (Spec (.of R))}
    {P : Lines 𝒳 (RelPic.over 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) :
    ∃ (x : PicCore.star (ResidueField R) ⟶ specialFibre 𝒳)
      (P₀ : PicCore.Lines (specialFibre 𝒳)
        (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue R)))).alg)),
      PicCore.RepresentsZero (specialFibre 𝒳) x
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue R)))) P₀ := by
  sorry

end SectionConjecture.RelPic

namespace SectionConjecture.SmoothProjCurve

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- (Step 2 of #2313.) Let `O` be a henselian discrete valuation ring of a field `K` of
characteristic `0`, `X` a smooth projective curve over `K` with function field `F`, and `v_i`
finitely many (at least one) valuations of `F` over `O` whose residue fields are function fields
over `κ(O)`. Then `X` has a normal model whose components are exactly the centres of the `v_i`.

Proof: each `v_i` is a component valuation of some normal model
(`exists_normalModel_isComponentValuation`, N1a), a common normal model has them all
(`NormalModel.exists_join`, N1j), and contracting the other components gives the model
(`NormalModel.exists_contract`, N1b). -/
theorem NormalModel.exists_isComponentValuation_iff [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) {V : Type} [Finite V] [Nonempty V]
    (v : V → ValuationSubring F) (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i))) :
    ∃ 𝒳 : X.NormalModel O, (∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ) ∧
      ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ := by
  classical
  have := Fintype.ofFinite V
  choose 𝒳 ξ h using fun i =>
    exists_normalModel_isComponentValuation ηX hη hF (v i) (hv i) (hκ i)
  obtain ⟨𝒴, ζ, hζ⟩ := NormalModel.exists_join ηX hη hF 𝒳 v ξ h
  obtain ⟨𝒵, h1, h2⟩ := 𝒴.exists_contract ηX hη hF (Finset.univ.image v)
    (Finset.univ_nonempty.image v) fun u hu => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨_, hζ i⟩
  refine ⟨𝒵, fun i => h1 _ (Finset.mem_image_of_mem v (Finset.mem_univ i)), fun ζ' hζ' => ?_⟩
  obtain ⟨u, hu, hζu⟩ := h2 ζ' hζ'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨i, hζu⟩

/-- **The normalizations of the components, indexed by their valuations.** Let `𝒳` be a normal
model with reduced special fibre whose components are exactly the centres of the distinct
valuations `v_i`. Then the normalizations of the components of the special fibre (N6,
`NormalModel.exists_normalization`) can be indexed by the `v_i`: `C_i` has function field
`κ(v_i)`, and `ν_i` maps onto the component of `v_i`.

N6 gives the normalizations indexed by a type `W` with injective valuations `val : W → F`, each the
valuation of a component, and every component has one of them. By
`NormalModel.IsComponentValuation.eq` (proved in #2283) the maps `val` and `v` have the same
image, so `val = v ∘ e` for a bijection `e : W ≃ V`, and the family can be reindexed along `e`. -/
theorem NormalModel.exists_normalization_of_components [IsDiscreteValuationRing O]
    [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O) (ηX : SAV.spec K F ⟶ X.toOver)
    (hη : Flat ηX.left ∧ Mono ηX.left) (hF : IsCurveFunctionField K F)
    (hred : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X) {V : Type} [Fintype V]
    (v : V → ValuationSubring F) (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ) :
    ∃ (C : V → SmoothProjCurve (ResidueField O))
      (ν : ∀ i, (C i).toSFT ⟶ 𝒳.fibre (algebraMap O (ResidueField O))),
      ReducedCurve.IsNormalization ν ∧
      (∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ ∧
        ∃ y, ((ν i).hom ≫ pullback.fst _ _).base y = ζ) ∧
      ∀ i, ∃ ηv : (letI := FundamentalInequality.residueAlgebra (hv i);
          SAV.spec (ResidueField O) (ResidueField (v i)) ⟶ (C i).toOver),
        Flat ηv.left ∧ Mono ηv.left := by
  sorry

/-- **A normal model with unramified components is geometrically reduced.** If every component of
the special fibre of the normal model `𝒳` has a valuation with ramification index `1` over `O`, and
`κ(O)` is perfect, then `𝒳 → Spec O` has geometrically reduced fibres.

The special fibre is reduced along every field over `κ(O)` (`NormalModel.isReduced_specialFibre`,
N1r), and the generic fibre `X` is smooth, hence geometrically reduced. -/
theorem NormalModel.geometricallyReduced [IsDiscreteValuationRing O]
    [PerfectField (ResidueField O)] (𝒳 : X.NormalModel O) (ηX : SAV.spec K F ⟶ X.toOver)
    (hη : Flat ηX.left ∧ Mono ηX.left)
    (he : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ v, 𝒳.IsComponentValuation ηX v ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, v.valuation x = v.valuation (algebraMap K F c)) :
    GeometricallyReduced 𝒳.toSFT.π := by
  sorry

/-- **A normal model is geometrically connected.** `𝒳 → Spec O` has geometrically connected
fibres: the special fibre is connected along every field over `κ(O)`
(`NormalModel.connectedSpace_fibre`, N8), and the generic fibre `X` is geometrically connected. -/
theorem NormalModel.geometricallyConnected [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O) :
    GeometricallyConnected 𝒳.toSFT.π := by
  sorry

/-- **The generic fibre of a normal model is smooth.** `RelPic.genericFibre`, the base change of
`𝒳` to the fraction field `FractionRing O`, is smooth: it is isomorphic to `X` base changed along
`K ≅ FractionRing O`, through `𝒳.generic`. -/
theorem NormalModel.smooth_genericFibre (𝒳 : X.NormalModel O) :
    Smooth (RelPic.genericFibre 𝒳.toSFT).π := by
  sorry

/-- **The fibres of a normal model have dimension at most `1`.** For every point `t` of `Spec O`
the fibre of `𝒳` over `t` has dimension at most `1`: the generic fibre is the curve `X`, and the
special fibre has dimension `1` (`NormalModel.connectedSpace_fibre`, N8, along the residue
field). -/
theorem NormalModel.topologicalKrullDim_fiber_le [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (t : Spec (.of O)) :
    topologicalKrullDim (𝒳.toSFT.π.fiber t) ≤ 1 := by
  sorry

/-- **A normal model with reduced special fibre has a section** over a henselian base with
algebraically closed residue field.

The special fibre is reduced, of finite type over the perfect field `κ(O)`, hence smooth over `κ(O)`
on a dense open subset (The Stacks Project, Lemma 33.25.7, Tag 056V); take a closed point `x` there.
`𝒳` is flat over `O` with fibre smooth at `x`, so `𝒳 → Spec O` is smooth at `x`
(A. Grothendieck, J. Dieudonné, EGA IV₄, Théorème 17.5.1). As `O` is henselian and `κ(O)` is
separably closed, the point `x` lifts to a section (EGA IV₄, Corollaire 18.5.17; openai/math's
`Hensel.smooth_strict_lift` on the smooth locus). -/
theorem NormalModel.exists_section [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (hred : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X) :
    Nonempty (SFT.base _ ⟶ 𝒳.toSFT) := by
  sorry

/-- **The Euler characteristic of the generic fibre of a normal model** is `1 − g`, where `g` is the
genus of the function field `F` of `X`: the base change of `𝒳` along `O → K` is `X` (through
`𝒳.generic`), and `χ(𝒪_X) = 1 − g` (`SmoothProjCurve.euler_eq_one_sub_genus`, N10). -/
theorem NormalModel.euler_genericFibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) :
    (RingSh.free (𝒳.toSFT.baseChange (Spec.map (CommRingCat.ofHom (algebraMap O K)))).X.𝒪
        Unit).euler (𝒳.toSFT.baseChange (Spec.map (CommRingCat.ofHom (algebraMap O K)))).π =
      1 - (TauCeti.genus K F : ℤ) := by
  sorry

/-- **`h¹` of the special fibre of a normal model** is the genus `g` of `X`, when the special fibre
is reduced and the residue field algebraically closed.

Proof: `χ(𝒪)` is the same on both fibres (`Standard.euler_specialFibre_eq`, N4), it is `1 − g` on
the generic fibre (`NormalModel.euler_genericFibre`), and `1 − h¹` on the reduced connected proper
special fibre of dimension `1` (`ReducedCurve.euler_eq_one_sub_h1`, N9, with N8). -/
theorem NormalModel.h1_specialFibre [IsDiscreteValuationRing O] [IsAlgClosed (ResidueField O)]
    (𝒳 : X.NormalModel O) (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F)
    (hred : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X) :
    ReducedCurve.h1 (𝒳.fibre (algebraMap O (ResidueField O))) = TauCeti.genus K F := by
  have hφ : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
    IsLocalRing.ker_residue
  obtain ⟨hc, hd⟩ := 𝒳.connectedSpace_fibre (algebraMap O (ResidueField O)) hφ
  have : IsProper 𝒳.toSFT.π := inferInstanceAs (IsProper 𝒳.sch.hom)
  have : Flat 𝒳.toSFT.π := inferInstanceAs (Flat 𝒳.sch.hom)
  have : IsProper (𝒳.fibre (algebraMap O (ResidueField O))).π := by
    dsimp [NormalModel.fibre, SFT.baseChange]
    infer_instance
  have : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X := hred
  have : ConnectedSpace (𝒳.fibre (algebraMap O (ResidueField O))).X := hc
  have h4 := Standard.euler_specialFibre_eq (K := K) 𝒳.toSFT (algebraMap O (ResidueField O)) hφ
  rw [ReducedCurve.euler_eq_one_sub_h1 hd, 𝒳.euler_genericFibre ηX hη hF] at h4
  omega

/-- **`h¹` of a smooth projective curve over an algebraically closed field is its genus**: if `C`
has function field `L` over `κ`, then `h¹(𝒪_C) = g(L)`. Both `1 − h¹(𝒪_C)`
(`ReducedCurve.euler_eq_one_sub_h1`, N9) and `1 − g(L)` (`SmoothProjCurve.euler_eq_one_sub_genus`,
N10) are `χ(𝒪_C)`. -/
theorem h1_eq_genus {κ : Type} [Field κ] [IsAlgClosed κ] (C : SmoothProjCurve κ) {L : Type}
    [Field L] [Algebra κ L] (ηX : SAV.spec κ L ⟶ C.toOver) (hη : Flat ηX.left ∧ Mono ηX.left) :
    ReducedCurve.h1 C.toSFT = TauCeti.genus κ L := by
  sorry

/-- **The `Pic⁰` of a curve over an algebraically closed field is its Jacobian.** Let `C` and `C'`
be smooth projective curves over an algebraically closed field `κ` with the same function field
`L`, and `𝒥C` an Abel–Jacobi system of `C`. Then the rigidified `Pic⁰` of `C'` at some point is
represented by a proper group scheme `D` (`PicCore.RepresentsZero`), and `D` is isomorphic to the
Jacobian of `C` as a group scheme.

`C ≅ C'`, as both are the smooth projective curve with function field `L`
(`Standard.exists_unique_model_hom`). openai/math's `PicCore.Picard.exists_rep` represents
`Pic⁰` of `C'` at a point by a projective group scheme. It is the Albanese variety of `C'`
(`JacobianExistence.isAlbanese_of_abelFamily`), and so is the Jacobian of `C`, transported along
`C ≅ C'`; Albanese varieties are unique up to unique isomorphism. -/
theorem exists_representsZero_jacobian {κ : Type} [Field κ] [IsAlgClosed κ]
    (C C' : SmoothProjCurve κ) (𝒥C : C.AbelJacobiSystem) {L : Type} [Field L] [Algebra κ L]
    (ηX : SAV.spec κ L ⟶ C.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (ηX' : SAV.spec κ L ⟶ C'.toOver) (hη' : Flat ηX'.left ∧ Mono ηX'.left) :
    ∃ (y : PicCore.star κ ⟶ C'.toSFT) (D : AGp (Sp κ))
      (P : PicCore.Lines C'.toSFT (PicCore.over D.alg)),
      PicCore.RepresentsZero C'.toSFT y D P ∧ IsProper D.alg.π ∧
        ∃ θ : D.over ≅ (ofTC 𝒥C.J).sch, IsMonHom θ.hom := by
  sorry

/-- **The relative `Pic⁰` of a normal model is a good model of the Jacobian.** Let `𝒳` be a normal
model of `X` with a section `s`, and let `𝒥` with `P` represent its rigidified relative `Pic⁰`
(`RelPic.RepresentsZero`). If `𝒥` is proper and smooth with geometrically connected fibres, it is
a good model of the Jacobian `J` of any Abel–Jacobi system of `X`.

The generic fibre of `𝒥` represents the rigidified `Pic⁰` of `X`, along the generic point of `s`
(`RelPic.RepresentsZero.baseChange`). So it is an Albanese variety of `X` at that point
(`JacobianExistence.isAlbanese_of_abelFamily`), as `J` is (`AbelJacobiSystem.isAlbanese`). The
isomorphism of Albanese varieties is one of group schemes. -/
theorem NormalModel.exists_goodModel_of_representsZero [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (𝒥X : X.AbelJacobiSystem) {s : SFT.base _ ⟶ 𝒳.toSFT}
    {𝒥 : AGp (Spec (.of O))} {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)}
    (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P) [IsProper 𝒥.alg.π] [Smooth 𝒥.alg.π]
    [GeometricallyConnected 𝒥.alg.π] :
    ∃ (𝒜 : (ofTC 𝒥X.J).GoodModel O) (θ : 𝒜.sch ≅ 𝒥.over), IsMonHom θ.hom := by
  sorry

/-- (Step 1 of #2313, the missing step for `hV` of N5a.) **The components of positive genus are
all the valuations of positive genus.** Let `O` be a henselian discrete valuation ring of a field of
characteristic `0` with algebraically closed residue field. Let `𝒳` be a normal model whose
components are exactly the centres of the distinct valuations `v_i`, all with ramification index
`1`, such that `Σ_i g(κ(v_i)) = g(F)`. Then every valuation `u` of `F` over `O` with ramification
index `1`, whose residue field is a function field of positive genus, is one of them: it is the
valuation of a component of `𝒳`.

So every automorphism of `X` over `K` permutes the components of positive genus.

Proof. Otherwise the valuations `v_i` and `u` are the component valuations of a normal model `𝒴`
(N1a, N1j and N1b, as in `NormalModel.exists_isComponentValuation_iff`). Its special fibre is
reduced, as all components have `e = 1` (N1r), and connected of dimension `1` (N8). By N6, N4, N9
and N10, `ReducedCurve.sum_h1_le` (N2a) gives `Σ_i g(κ(v_i)) + g(κ(u)) ≤ h¹(𝒴_s) = g(F)`, so
`g(κ(u)) = 0`. -/
theorem NormalModel.exists_isComponentValuation_of_genus_pos [CharZero K]
    [IsDiscreteValuationRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
    (𝒳 : X.NormalModel O) (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) {V : Type} [Fintype V] (v : V → ValuationSubring F)
    (hinj : Function.Injective v) (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    (u : ValuationSubring F) (hu : u.comap (algebraMap K F) = O)
    (heu : ∀ x : F, x ≠ 0 → ∃ c : K, u.valuation x = u.valuation (algebraMap K F c))
    (hκu : letI := FundamentalInequality.residueAlgebra hu
      TauCeti.IsFunctionField (ResidueField O) (ResidueField u))
    (hgu : 0 < (letI := FundamentalInequality.residueAlgebra hu
      TauCeti.genus (ResidueField O) (ResidueField u))) :
    ∃ ζ, 𝒳.IsComponentValuation ηX u ζ := by
  sorry

/-- (Step 5 of #2313, the comparisons of `NormalModel.action_specialFibre`.) **The comparisons
`θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ D`.** In the situation of `NormalModel.action_specialFibre`, there
are isomorphisms of group schemes `θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ D = 𝒥_κ` such that
* under `θ`, `τ_*` is the endomorphism classifying the pullback of `P` along `τ⁻¹`, normalized
  along `s`, for every automorphism `τ` of `X_L` and every field `L ⊇ K`
  (`NormalModel.IsAutEquivariant`);
* under `e`, `P₀` is the base change of `P` to the special fibre, normalized along `x`.

They are chosen before `Ω`, `τ` and `ν`, from `P`, `P₀`, `s`, `x`, `𝒥X` and `𝒜` alone. `θ` extends
the identification of `J` with `𝒥_K` under which the Abel–Jacobi map at `s_K` classifies the
normalized `𝒪(z)`.

Proof outline. First `𝒥` is proper, as in `exists_goodModel_splitting_of_valuations`: by #2231
(`ReducedCurve.exists_picZero_splitting`; S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
Springer, 1990, §9.2, Corollary 11) the `Pic⁰` of the special fibre is a direct factor of the
product of the Jacobians of the `C_i`, so `D` is proper (`AGp.isProper_of_sum_eq_id`), and so is
`𝒥` (`Standard.isProper_of_isProper_specialFibre`, N3). So `𝒥` and `𝒜` are abelian schemes, the
Néron models of their generic fibres (*loc. cit.*, §1.2, Proposition 8). The generic fibre of `𝒥`
with the base change of `P` represents the rigidified `Pic⁰` of `X` at `s_K`
(`RelPic.RepresentsZero.baseChange`; *loc. cit.*, §8.1, Proposition 4), and `z ↦ 𝒪(z − s_K)` is an
Albanese map (`JacobianExistence.isAlbanese_of_abelFamily`; J. S. Milne, *Jacobian varieties*, in
*Arithmetic Geometry*, Springer, 1986, Proposition 6.1). So `J ≅ 𝒥_K` compatibly with the
Abel–Jacobi maps at `s_K`, and this extends to `θ` by the Néron mapping property (*loc. cit.*,
§1.2, Definition 1). Over a field `L ⊇ K` the Abel–Jacobi map at `s_L` still classifies the
normalized `𝒪(z)` (`AbelJacobiSystem.abelJacobi_baseChange`, `RelPic.baseLine_abelFamily`), and the
pullback of `𝒪(z − s)` along `τ⁻¹` is `𝒪(τz − τs)`. So `θ_L τ_*` and `b θ_L` agree on the image of
the Abel–Jacobi map, which generates `J_L`. For `e`: the base change of `P` to the special fibre,
normalized along `x`, represents the `Pic⁰` of `𝒳_κ` at `x`, as `P₀` does
(`RelPic.RepresentsZero.baseChange`). So it is the pullback of `P₀` along an automorphism of `D`
(`PicCore.RepresentsZero.exists_iso`), which is `e`, as `𝒥 ×_O κ` and `D` have the same underlying
scheme.

This needs further decomposition. -/
theorem NormalModel.exists_comparisons [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (𝒥X : X.AbelJacobiSystem) (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) {V : Type} [Fintype V] (v : V → ValuationSubring F)
    (hinj : Function.Injective v) (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {s : SFT.base _ ⟶ 𝒳.toSFT} {𝒥 : AGp (Spec (.of O))}
    {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)} (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P)
    (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {x : PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT}
    {P₀ : PicCore.Lines (RelPic.specialFibre 𝒳.toSFT)
      (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).alg)}
    (r₀ : PicCore.RepresentsZero (RelPic.specialFibre 𝒳.toSFT) x
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀)
    {C : V → SmoothProjCurve (ResidueField O)}
    (ν : ∀ i, (C i).toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) (hν : ReducedCurve.IsNormalization ν)
    (hνv : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ ∧
      ∃ y, ((ν i).hom ≫ pullback.fst _ _).base y = ζ) :
    ∃ (θ : 𝒜.sch ≅ 𝒥.over)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over),
      IsMonHom θ.hom ∧ IsMonHom e.hom ∧ 𝒳.IsAutEquivariant 𝒥X s P θ ∧
      PicCore.specializeLine _ e.hom P₀ = PicCore.normalize x
        (RelPic.baseLine (𝒳.toSFT.cart (Spec.map (CommRingCat.ofHom (residue O))))
          (𝒥.cart (Spec.map (CommRingCat.ofHom (residue O)))).alg P) := by
  sorry

/-- (Step 5 of #2313, descent and extension in `NormalModel.action_specialFibre`.) **Every
automorphism of `X_Ω` reduces to an automorphism of the special fibre.** In the situation of
`NormalModel.action_specialFibre`, let `W` be a valuation subring over `O` of an algebraically
closed field `Ω ⊇ K`. Then every automorphism `τ` of `X_Ω` reduces to an automorphism `α` of
`𝒳_κ` (`NormalModel.ReducesTo`): for a finite extension `K'` of `K` in `Ω`, `τ` extends to an
automorphism of `𝒳 ⊗_O O'`, `O' = W ∩ K'`, with special fibre `α`.

Proof outline. `τ` is defined over a finite extension `K'` of `K` in `Ω`
(`SmoothProjCurve.exists_aut_descent`). As `O` is henselian, `O' = W ∩ K'` is the integral
closure of `O` in `K'` (The Stacks Project, Lemma 10.153.3, Tag 04GG), a discrete valuation ring,
with residue field `κ` since `κ` is algebraically closed. So `𝒳 ⊗ O'` is a normal model of
`X_{K'}` (`NormalModel.isIntegral_stalkwiseNormal_baseChange`, N7) with special fibre `𝒳_κ`. Its
components are the centres of the extensions of the `v_i`, with `e = 1`, the same residue fields
and so the same genera, adding up to the genus of `X_{K'}`. So the automorphism of `X_{K'}`
permutes them (`NormalModel.exists_isComponentValuation_of_genus_pos` over `O'`, all of them having
positive genus), and it extends to an automorphism of `𝒳 ⊗ O'` (`NormalModel.exists_extend_aut`,
N5a; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.4, Corollary 4.3), whose
special fibre `α` is an automorphism of `𝒳_κ`.

This needs further decomposition. -/
theorem NormalModel.exists_reducesTo [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ TauCeti.genus K F) {V : Type} [Fintype V]
    (v : V → ValuationSubring F) (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
    (hW : W.comap (algebraMap K Ω) = O) (τ : Aut (X.baseChange Ω)) :
    ∃ α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT,
      IsIso α ∧ 𝒳.ReducesTo W τ α := by
  sorry

/-- (Step 5 of #2313.) **The action of sums of automorphisms on the special fibre.** Let `𝒳` be a
normal model whose components are exactly the centres of the valuations `v_i` (positive genus,
`e = 1`, `Σ_i g(κ(v_i)) = g(F)`), `𝒥` with `P` a representation of its relative `Pic⁰` at a section
`s`, and `𝒜` a good model of the Jacobian `J`. On the special fibre, `D = 𝒥_κ` represents `Pic⁰`
with `P₀`, the `ν_i` are the normalizations of the components, and `φ_i`, `ψ_i` satisfy the
functoriality of `ReducedCurve.exists_picZero_splitting` (#2231).

Then there are isomorphisms of group schemes `θ : 𝒜 ≅ 𝒥` and `e : 𝒥 ×_O κ ≅ 𝒥_κ` with the following
property. Let `τ_s` (`s ∈ M`) be automorphisms of `X_Ω` over an algebraically closed field `Ω`,
each fixing the extension `w_i` of `v_i` and acting trivially on `κ(w_i)`, and `ν` an endomorphism
of `J` with `ν_Ω = Σ_s τ_{s,*}`, extended to `Ν` on `𝒜`. Then the endomorphism `A` of `D` given by
`Ν` on the special fibre, through `θ` and `e`, acts on the `i`-th factor as multiplication by `|M|`:
`A φ_i = |M| φ_i` and `ψ_i A = |M| ψ_i`.

`θ` and `e` belong to the conclusion because they have to be chosen compatibly with `P` and `P₀`;
for arbitrary isomorphisms the statement fails, as composing `e` with an automorphism of `D`
conjugates `A` (riccardobrasca's review of #2321). `θ` is the extension (`𝒜` and `𝒥` being good
models) of the identification of `J` with the generic fibre of `𝒥` under which the Abel–Jacobi map
at the generic point of `s` is the classifying map of the normalized family `𝒪(z)`. Under `θ`, `τ_*`
is the endomorphism classifying the pullback of `P` along `τ⁻¹`, normalized along `s`; this is the
second missing step of #2313. It has to be stated over `K` and compared under every base change, so
it is part of this goal rather than a goal of its own. `e` is the comparison under which the base
change of `P` to the special fibre, normalized along `x`, is `P₀`.

Proof outline. Each `τ_s` is defined over a finite extension `K'` of `K` in `Ω`
(`SmoothProjCurve.exists_aut_descent`). `O' = W ∩ K'` is a discrete valuation ring over `O` with
the same residue field, so `𝒳 ⊗ O'` is a normal model of `X_{K'}`
(`NormalModel.isIntegral_stalkwiseNormal_baseChange`, N7), with the same special fibre. `τ_s`
permutes its components (`NormalModel.exists_isComponentValuation_of_genus_pos`), so it extends to
`T_s` on `𝒳 ⊗ O'` (`NormalModel.exists_extend_aut`, N5a). The special fibre `α_s` of `T_s` satisfies
`ν_i α_s = ν_i`, since `τ_s` acts trivially on `κ(w_i)`. Let `a_s` classify the normalized pullback
of `P₀` along `α_s⁻¹`; by #2231, `a_s φ_i = φ_i` and `ψ_i a_s = ψ_i`. Finally `A = Σ_s a_s`. On an
`O'`-point of `𝒜`, that is a normalized family on `𝒳 ⊗ O'`, both sides agree on the generic fibre
by the choice of `θ`, hence agree, `𝒜` being separated. Every `κ`-point of `D` lifts to `O'`
(Hensel), and `D` is reduced.

Proof: from `NormalModel.exists_comparisons`, `NormalModel.exists_reducesTo`,
`NormalModel.comp_eq_of_reducesTo`, `PicCore.RepresentsZero.exists_normalize_restrictLine`, `hfun`
and `NormalModel.eq_finsum_of_reducesTo`. -/
theorem NormalModel.action_specialFibre [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (𝒥X : X.AbelJacobiSystem) (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ TauCeti.genus K F) {V : Type} [Fintype V]
    (v : V → ValuationSubring F) (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    {s : SFT.base _ ⟶ 𝒳.toSFT} {𝒥 : AGp (Spec (.of O))}
    {P : RelPic.Lines 𝒳.toSFT (RelPic.over 𝒥.alg)} (r : RelPic.RepresentsZero 𝒳.toSFT s 𝒥 P)
    (𝒜 : (ofTC 𝒥X.J).GoodModel O)
    {x : PicCore.star (ResidueField O) ⟶ RelPic.specialFibre 𝒳.toSFT}
    {P₀ : PicCore.Lines (RelPic.specialFibre 𝒳.toSFT)
      (PicCore.over (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).alg)}
    (r₀ : PicCore.RepresentsZero (RelPic.specialFibre 𝒳.toSFT) x
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀)
    {C : V → SmoothProjCurve (ResidueField O)}
    (ν : ∀ i, (C i).toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) (hν : ReducedCurve.IsNormalization ν)
    (hνv : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ ∧
      ∃ y, ((ν i).hom ≫ pullback.fst _ _).base y = ζ)
    {Dv : V → AGp (Sp (ResidueField O))}
    (φ : ∀ i, 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶ Dv i)
    (ψ : ∀ i, Dv i ⟶ 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))))
    (hfun : ∀ (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) [IsIso α]
      (a : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
        𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) (i : V),
      PicCore.specializeLine _ (PicCore.toOver a.alg) P₀ =
        PicCore.normalize x (PicCore.restrictLine α P₀) →
      ν i ≫ α = ν i → a ≫ φ i = φ i ∧ ψ i ≫ a = ψ i) :
    ∃ (θ : 𝒜.sch ≅ 𝒥.over)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over),
      IsMonHom θ.hom ∧ IsMonHom e.hom ∧
      ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
        (_ : W.comap (algebraMap K Ω) = O) {FΩ : Type} [Field FΩ] [Algebra Ω FΩ]
        [Algebra F FΩ] [Algebra K FΩ] [IsScalarTower K Ω FΩ] [IsScalarTower K F FΩ]
        (_ : IsCurveFunctionField Ω FΩ)
        (_ : IntermediateField.adjoin Ω (Set.range (algebraMap F FΩ)) = ⊤)
        (ηΩ : SAV.spec Ω FΩ ⟶ X.baseChange Ω) (_ : Flat ηΩ.left ∧ Mono ηΩ.left)
        (_ : ηΩ.left ≫ pullback.fst _ _ =
          Spec.map (CommRingCat.ofHom (algebraMap F FΩ)) ≫ ηX.left)
        (w : V → ValuationSubring FΩ) (_ : ∀ i, (w i).comap (algebraMap F FΩ) = v i)
        (_ : ∀ i, (w i).comap (algebraMap Ω FΩ) = W)
        (M : Type) (τ : M → Aut (X.baseChange Ω)) (τF : M → FΩ ≃ₐ[Ω] FΩ),
        (∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ) →
        ∀ i, (∀ s, (w i).comap (τF s : FΩ →+* FΩ) = w i) →
          (∀ s, ∀ x ∈ w i, (w i).valuation (τF s x - x) < 1) →
          ∀ (y₀ : X.Point Ω) (νE : AbelianVariety.End 𝒥X.J),
            AbelianVariety.End.baseChange 𝒥X.J Ω νE = ∑ᶠ s, 𝒥X.autAction Ω y₀ (τ s) →
            ∀ Ν : 𝒜.sch ⟶ 𝒜.sch, 𝒜.IsExtension 𝒜 (AbelianVariety.End.toHom νE) Ν →
            ∀ A : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
                𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))),
              A.asOver = e.inv ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map
                (θ.inv ≫ Ν ≫ θ.hom) ≫ e.hom →
              A ≫ φ i = Nat.card M • φ i ∧ ψ i ≫ A = Nat.card M • ψ i := by
  classical
  obtain ⟨θ, e, hθ, heM, hθτ, heP⟩ := 𝒳.exists_comparisons 𝒥X ηX hη hF v hinj hv he hκ hsum
    hcomp hall r 𝒜 r₀ ν hν hνv
  refine ⟨θ, e, hθ, heM, ?_⟩
  intro Ω _ _ _ W hW FΩ _ _ _ _ _ _ hFΩ hgen ηΩ hηΩ hηΩη w hwv hwW M τ τF hτ i hfix htriv y₀ νE
    hνE Ν hΝ A hA
  -- Each `τ_s` reduces to an automorphism `α_s` of the special fibre, with `ν_i α_s = ν_i`.
  choose α hα hαr using fun m =>
    𝒳.exists_reducesTo ηX hη hF hg v hinj hv he hκ hpos hsum hcomp hall W hW (τ m)
  have hνα : ∀ m, ν i ≫ inv (α m) = ν i := fun m =>
    (IsIso.comp_inv_eq _).mpr (𝒳.comp_eq_of_reducesTo ηX hη hF (v i) (ν i) (hνv i) W hFΩ hgen
      ηΩ hηΩ hηΩη (w i) (hwv i) (hwW i) (τ m) (τF m) (hτ m) (hfix m) (htriv m) (hαr m)).symm
  -- `a_s` classifies the pullback of `P₀` along `α_s⁻¹`, normalized along `x`; by #2231 it is
  -- the identity on the `i`-th factor.
  choose a ha using fun m => r₀.exists_normalize_restrictLine (inv (α m))
  have h1 : ∀ m, a m ≫ φ i = φ i := fun m => (hfun (inv (α m)) (a m) i (ha m) (hνα m)).1
  have h2 : ∀ m, ψ i ≫ a m = ψ i := fun m => (hfun (inv (α m)) (a m) i (ha m) (hνα m)).2
  -- `A = Σ_s a_s`.
  have hAa := 𝒳.eq_finsum_of_reducesTo 𝒥X ηX hη hF hg r 𝒜 r₀ θ e hθ heM hθτ heP W τ α hαr a ha
    y₀ νE hνE Ν hΝ A hA
  -- So `A φ_i = |M| φ_i` and `ψ_i A = |M| ψ_i`; for infinite `M` both sides vanish.
  rcases finite_or_infinite M with hM | hM
  · have := Fintype.ofFinite M
    rw [hAa, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Preadditive.sum_comp,
      Preadditive.comp_sum]
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, and_self]
  · rw [Nat.card_eq_zero_of_infinite, zero_smul, zero_smul]
    by_cases h0 : ∃ m, a m = 0
    · obtain ⟨m, hm⟩ := h0
      have h1m := h1 m
      have h2m := h2 m
      rw [hm, Limits.zero_comp] at h1m
      rw [hm, Limits.comp_zero] at h2m
      rw [← h1m, ← h2m, Limits.comp_zero, Limits.zero_comp]
      exact ⟨rfl, rfl⟩
    · simp only [not_exists] at h0
      have hs : (Function.support a).Infinite := by
        rw [Set.eq_univ_of_forall fun m => Function.mem_support.mpr (h0 m)]
        exact Set.infinite_univ
      rw [hAa, finsum_of_infinite_support hs, Limits.zero_comp, Limits.comp_zero]
      exact ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- **Compact-type reduction over a strictly henselian base** (the core of #2313). Let `O` be a
henselian discrete valuation ring of a field `K` of characteristic `0` with algebraically closed
residue field `κ`. Let `X` be a smooth projective curve over `K` with function field `F` of genus
`g ≥ 2`, and `v_i` distinct valuations of `F` over `O` with ramification index `1`, whose residue
fields are function fields of positive genus over `κ` with `Σ_i g(κ(v_i)) = g`. Let `C_i` be the
curve over `κ` with function field `κ(v_i)`.

Then the Jacobian `J` of `X` has a good model `𝒜` over `O` with homomorphisms
`φ_i : 𝒜_κ → J(C_i)` and `ψ_i : J(C_i) → 𝒜_κ` such that `Σ_i ψ_i φ_i = 1`. Let `τ_s`, `s ∈ M`, be
automorphisms of `X_Ω` over an algebraically closed field `Ω`, each fixing the extension `w_i` of
`v_i` and acting trivially on `κ(w_i)`. Let `ν` be an endomorphism of `J` with `ν_Ω = Σ_s τ_{s,*}`,
and `Ν` its extension to `𝒜`. Then `Ν_κ φ_i = |M| φ_i` and `ψ_i Ν_κ = |M| ψ_i`, written
multiplicatively.

Proof: see the module docstring. Steps 2–4 are carried out here, step 5 is
`NormalModel.action_specialFibre`. -/
theorem exists_goodModel_splitting_of_valuations [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒥X : X.AbelJacobiSystem)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ TauCeti.genus K F) {V : Type} [Fintype V]
    [Nonempty V] (v : V → ValuationSubring F) (hinj : Function.Injective v)
    (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (C : V → SmoothProjCurve (ResidueField O)) (𝒥C : ∀ i, (C i).AbelJacobiSystem)
    (ηC : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      SAV.spec (ResidueField O) (ResidueField (v i)) ⟶ (C i).toOver)
    (hηC : ∀ i, Flat (ηC i).left ∧ Mono (ηC i).left) :
    ∃ (𝒜 : (ofTC 𝒥X.J).GoodModel O)
      (φ : ∀ i, (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒜.sch ⟶
        (ofTC (𝒥C i).J).sch)
      (ψ : ∀ i, (ofTC (𝒥C i).J).sch ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒜.sch),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ ∏ i, (φ i ≫ ψ i) = 𝟙 _ ∧
      ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω)
        (_ : W.comap (algebraMap K Ω) = O) {FΩ : Type} [Field FΩ] [Algebra Ω FΩ]
        [Algebra F FΩ] [Algebra K FΩ] [IsScalarTower K Ω FΩ] [IsScalarTower K F FΩ]
        (_ : IsCurveFunctionField Ω FΩ)
        (_ : IntermediateField.adjoin Ω (Set.range (algebraMap F FΩ)) = ⊤)
        (ηΩ : SAV.spec Ω FΩ ⟶ X.baseChange Ω) (_ : Flat ηΩ.left ∧ Mono ηΩ.left)
        (_ : ηΩ.left ≫ pullback.fst _ _ =
          Spec.map (CommRingCat.ofHom (algebraMap F FΩ)) ≫ ηX.left)
        (w : V → ValuationSubring FΩ) (_ : ∀ i, (w i).comap (algebraMap F FΩ) = v i)
        (_ : ∀ i, (w i).comap (algebraMap Ω FΩ) = W)
        (M : Type) (τ : M → Aut (X.baseChange Ω)) (τF : M → FΩ ≃ₐ[Ω] FΩ),
        (∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ) →
        ∀ i, (∀ s, (w i).comap (τF s : FΩ →+* FΩ) = w i) →
          (∀ s, ∀ x ∈ w i, (w i).valuation (τF s x - x) < 1) →
          ∀ (y₀ : X.Point Ω) (ν : AbelianVariety.End 𝒥X.J),
            AbelianVariety.End.baseChange 𝒥X.J Ω ν = ∑ᶠ s, 𝒥X.autAction Ω y₀ (τ s) →
            ∀ Ν : 𝒜.sch ⟶ 𝒜.sch, 𝒜.IsExtension 𝒜 (AbelianVariety.End.toHom ν) Ν →
              (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map Ν ≫ φ i =
                  φ i ^ Nat.card M ∧
                ψ i ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map Ν =
                  ψ i ^ Nat.card M := by
  classical
  -- Step 2: the normal model with components the `v_i`, and its special fibre.
  obtain ⟨𝒳, hcomp, hall⟩ := NormalModel.exists_isComponentValuation_iff ηX hη hF v hv hκ
  have he' : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ u, 𝒳.IsComponentValuation ηX u ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, u.valuation x = u.valuation (algebraMap K F c) := fun ξ hξ => by
    obtain ⟨i, hi⟩ := hall ξ hξ
    exact ⟨v i, hi, he i⟩
  have hφ : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
    IsLocalRing.ker_residue
  have hred := 𝒳.isReduced_specialFibre ηX hη he' (algebraMap O (ResidueField O)) hφ
  obtain ⟨hc, hd⟩ := 𝒳.connectedSpace_fibre (algebraMap O (ResidueField O)) hφ
  obtain ⟨C', ν, hν, hνv, hηv⟩ :=
    𝒳.exists_normalization_of_components ηX hη hF hred v hinj hv hcomp hall
  obtain ⟨s⟩ := 𝒳.exists_section hred
  -- Step 4, first half: `h¹(𝒳_κ) = g = Σ_i h¹(C_i)`.
  have hh : ReducedCurve.h1 (𝒳.fibre (algebraMap O (ResidueField O))) =
      ∑ i, ReducedCurve.h1 (C' i).toSFT := by
    rw [𝒳.h1_specialFibre ηX hη hF hred, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let := FundamentalInequality.residueAlgebra (hv i)
    obtain ⟨ηv, hηv'⟩ := hηv i
    exact (h1_eq_genus (C' i) ηv hηv').symm
  -- Step 3: the relative `Pic⁰` of `𝒳` (P1′), smooth with geometrically connected fibres.
  have : IsProjective 𝒳.toSFT.π := inferInstanceAs (IsProjective 𝒳.sch.hom)
  have : Flat 𝒳.toSFT.π := inferInstanceAs (Flat 𝒳.sch.hom)
  have : IsProper 𝒳.toSFT.π := inferInstanceAs (IsProper 𝒳.sch.hom)
  have := 𝒳.geometricallyConnected
  have := 𝒳.geometricallyReduced ηX hη he'
  have := 𝒳.smooth_genericFibre
  obtain ⟨𝒥, P, r⟩ := RelPic.exists_representsZero_of_h1_eq 𝒳.toSFT hd s ν hν hh
  have : Smooth 𝒥.alg.π := r.smooth 𝒳.topologicalKrullDim_fiber_le
  have : GeometricallyConnected 𝒥.alg.π := r.geometricallyConnected
  -- Step 4, second half: the splitting of `Pic⁰` of the special fibre (#2231).
  obtain ⟨x, P₀, r₀⟩ := r.exists_specialFibre
  have : IsProper (𝒳.fibre (algebraMap O (ResidueField O))).π := by
    dsimp [NormalModel.fibre, SFT.baseChange]
    infer_instance
  have : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X := hred
  have : ConnectedSpace (𝒳.fibre (algebraMap O (ResidueField O))).X := hc
  have hrep : ∀ i, ∃ (y : PicCore.star (ResidueField O) ⟶ (C' i).toSFT)
      (D : AGp (Sp (ResidueField O))) (P : PicCore.Lines (C' i).toSFT (PicCore.over D.alg)),
      PicCore.RepresentsZero (C' i).toSFT y D P ∧ IsProper D.alg.π ∧
        ∃ θ : D.over ≅ (ofTC (𝒥C i).J).sch, IsMonHom θ.hom := fun i => by
    let := FundamentalInequality.residueAlgebra (hv i)
    obtain ⟨ηv, hηv'⟩ := hηv i
    exact exists_representsZero_jacobian (C i) (C' i) (𝒥C i) (ηC i) (hηC i) ηv hηv'
  choose y Dv Pv rv hDv θC hθC using hrep
  obtain ⟨φ', ψ', -, -, -, hsum', hfun⟩ :=
    ReducedCurve.exists_picZero_splitting hd ν hν hh r₀ y Dv Pv rv
  -- So the special fibre of `𝒥` is proper, hence `𝒥` is proper (N3), and a good model.
  have : IsProper 𝒥.alg.π := Standard.isProper_of_isProper_specialFibre 𝒥.alg 𝒥.zeroHom
    (residue O) IsLocalRing.ker_residue (AGp.isProper_of_sum_eq_id φ' ψ' hsum' hDv)
  obtain ⟨𝒜, -, -⟩ := 𝒳.exists_goodModel_of_representsZero 𝒥X r
  -- Step 5: the comparisons `θ`, `e` and the action of sums of automorphisms.
  obtain ⟨θ, e, hθ, heM, hact⟩ := 𝒳.action_specialFibre 𝒥X ηX hη hF hg v hinj hv he hκ hpos hsum
    hcomp hall r 𝒜 r₀ ν hν hνv φ' ψ' hfun
  let e₁ := (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).mapIso θ ≪≫ e
  have : IsMonHom e₁.hom := by
    change IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map θ.hom ≫ e.hom)
    infer_instance
  have hθC' := hθC
  refine ⟨𝒜, fun i => e₁.hom ≫ (φ' i).asOver ≫ (θC i).hom,
    fun i => ((θC i).inv ≫ (ψ' i).asOver) ≫ e₁.inv, fun i => inferInstance,
    fun i => inferInstance, ?_, ?_⟩
  · -- `Σ_i ψ_i φ_i = 1`
    have h := Standard.finsetProd_conj_eq_id e₁ (fun i => (φ' i).asOver ≫ (θC i).hom)
      (fun i => (θC i).inv ≫ (ψ' i).asOver) (by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← AGp.asOver_comp]
        rw [← AGp.asOver_sum, hsum', AGp.asOver_id])
    simpa only [Category.assoc] using h
  · -- Step 5: the action of `Ν` on the special fibre.
    intro Ω _ _ _ W hW FΩ _ _ _ _ _ _ hFΩ hgen ηΩ hηΩ hηΩη w hwv hwW M τ τF hτ i hfix htriv
      y₀ νE hνE Ν hΝ
    have := hΝ.1
    obtain ⟨A, hA⟩ := AGp.exists_asOver (e.inv ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map (θ.inv ≫ Ν ≫ θ.hom) ≫ e.hom)
    obtain ⟨h1, h2⟩ := hact W hW hFΩ hgen ηΩ hηΩ hηΩη w hwv hwW M τ τF hτ i hfix htriv y₀ νE hνE
      Ν hΝ A hA
    have hc : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).map Ν ≫ e₁.hom =
        e₁.hom ≫ A.asOver := by
      rw [hA]
      simp only [e₁, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
        ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
    refine Standard.conj_pow_of_comm e₁ hc ((φ' i).asOver ≫ (θC i).hom) ((θC i).inv ≫ (ψ' i).asOver)
      (Nat.card M) ?_ ?_
    · rw [← Category.assoc, ← AGp.asOver_comp, h1, AGp.asOver_nsmul, MonObj.pow_comp]
    · rw [Category.assoc, ← AGp.asOver_comp, h2, AGp.asOver_nsmul, MonObj.comp_pow]

end SectionConjecture.SmoothProjCurve
