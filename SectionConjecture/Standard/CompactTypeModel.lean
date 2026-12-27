import SectionConjecture.Standard.PicardComparison.Comparison
import SectionConjecture.Standard.CurveNormalModels
import SectionConjecture.Standard.CompactTypeAction
import SectionConjecture.Standard.NormalModelFibres
import SectionConjecture.Standard.RelativePicGluing
import SectionConjecture.Standard.ProperOfSpecialFibre
import SectionConjecture.Standard.RelativePicZero
import SectionConjecture.Standard.CurveModelIso
import SectionConjecture.Standard.NormalModelJacobian
import SectionConjecture.Standard.PicardZeroCurve
import SectionConjecture.Foundations.DeckAction
import SectionConjecture.AbelianVarieties.GoodReductionHom
import OAI.ArithmeticGeometry.Models.SpreadingOut.ProperProducts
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
  Step 5 is proved here from the lemmas of `Standard/CompactTypeAction.lean` and from two results
  of this file, `NormalModel.isComponentValuation_comap_aut` (proved) and the goal
  `NormalModel.exists_comparisons`, whose arguments use the lemmas of this file.

The goal divides here because each glue lemma is a separate argument about normal models, Picard
schemes or monoid objects. The main difficulty stays in the goals of #2175 and #1937, in #2231,
and in the goals of step 5, chiefly the comparison `NormalModel.exists_comparisons`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj CategoryTheory.Obj
open SectionConjecture.SmoothProjCurve.GoodModel (comapRingHom)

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
  classical
  open OAI.ArithmeticGeometry.Models.SpreadingOut.ProperProducts.Construction in
  let M := (proper_family_has_product (fun v => (Dv v).over) hp).some
  let f : D.over ⟶ M.obj := M.lift D.over fun v => (φ v).asOver
  let g : M.obj ⟶ D.over := ∏ v, (M.projection v ≫ (ψ v).asOver)
  have hfg : f ≫ g = 𝟙 _ := by
    rw [SectionConjecture.Standard.comp_finsetProd_monObj]
    simp only [f, M.lift_projection_assoc, ← asOver_comp]
    rw [← asOver_sum, h, asOver_id]
  have hfg' : f.left ≫ g.left = 𝟙 _ := by rw [← Over.comp_left, hfg, Over.id_left]
  have := M.proper
  have : IsSeparated (g.left ≫ D.over.hom) := by
    rw [Over.w g]
    infer_instance
  have : IsSeparated g.left := IsSeparated.of_comp g.left D.over.hom
  have : IsClosedImmersion (f.left ≫ g.left) := by
    rw [hfg']
    infer_instance
  have : IsClosedImmersion f.left := IsClosedImmersion.of_comp f.left g.left
  change IsProper D.over.hom
  rw [← Over.w f]
  infer_instance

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
  refine ⟨⟨pullback.lift (Spec.map (CommRingCat.ofHom (residue R)) ≫ s.hom) (𝟙 _)
      (by simp [s.over]), pullback.lift_snd ..⟩,
    baseLine (SFT.cart 𝒳 _) (AGp.cart 𝒥 _).alg P, ?_⟩
  exact RepresentsZero.baseChange s r (SFT.cart 𝒳 _) (AGp.cart 𝒥 _) (pullback.lift_fst ..)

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
  obtain ⟨W, _, C, ν, val, hval, hν, hvinj, hvcomp, hvall, hvη⟩ :=
    𝒳.exists_normalization ηX hη hF hred
  have hf (i : V) : ∃ w, val w = v i := by
    obtain ⟨ζ, hζ⟩ := hcomp i
    obtain ⟨w, hw⟩ := hvall ζ hζ.1
    exact ⟨w, hζ.eq 𝒳 hw⟩
  have hg (w : W) : ∃ i, v i = val w := by
    obtain ⟨ζ, hζ, -⟩ := hvcomp w
    obtain ⟨i, hi⟩ := hall ζ hζ.1
    exact ⟨i, hζ.eq 𝒳 hi⟩
  choose f hf using hf
  choose g hg using hg
  let e : V ≃ W :=
    { toFun := f
      invFun := g
      left_inv := fun i => hinj (by rw [hg, hf])
      right_inv := fun w => hvinj (by rw [hf, hg]) }
  have he (i : V) : val (e i) = v i := hf i
  refine ⟨fun i => C (e i), fun i => ν (e i), ⟨fun i => hν.finite (e i), fun x => ?_, ?_⟩,
    fun i => by rw [← he i]; exact hvcomp (e i), fun i => ?_⟩
  · obtain ⟨w, y, hy⟩ := hν.surjective x
    obtain ⟨i, rfl⟩ := e.surjective w
    exact ⟨i, y, hy⟩
  · obtain ⟨U, hU, hoi, hdisj⟩ := hν.birational
    exact ⟨U, hU, fun i => hoi (e i), fun i j y z h hU => e.injective (hdisj _ _ y z h hU)⟩
  · have key : ∀ (u : ValuationSubring F) (hu : u.comap (algebraMap K F) = O), u = v i →
        (∃ ηv : (letI := FundamentalInequality.residueAlgebra hu;
          SAV.spec (ResidueField O) (ResidueField u) ⟶ (C (e i)).toOver),
          Flat ηv.left ∧ Mono ηv.left) →
        ∃ ηv : (letI := FundamentalInequality.residueAlgebra (hv i);
          SAV.spec (ResidueField O) (ResidueField (v i)) ⟶ (C (e i)).toOver),
          Flat ηv.left ∧ Mono ηv.left := by
      rintro u hu rfl h
      exact h
    exact key _ (hval (e i)) (he i) (hvη (e i))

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
  constructor
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro κ _ _
  rcases NormalModel.injective_or_ker_eq_maximalIdeal (algebraMap O κ) with h | h
  · exact (𝒳.isReduced_connectedSpace_of_injective (algebraMap O κ) h).1
  · exact 𝒳.isReduced_specialFibre ηX hη he (algebraMap O κ) h

/-- **A normal model is geometrically connected.** `𝒳 → Spec O` has geometrically connected
fibres: the special fibre is connected along every field over `κ(O)`
(`NormalModel.connectedSpace_fibre`, N8), and the generic fibre `X` is geometrically connected. -/
theorem NormalModel.geometricallyConnected [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O) :
    GeometricallyConnected 𝒳.toSFT.π := by
  constructor
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro κ _ _
  rcases NormalModel.injective_or_ker_eq_maximalIdeal (algebraMap O κ) with h | h
  · exact (𝒳.isReduced_connectedSpace_of_injective (algebraMap O κ) h).2
  · exact (𝒳.connectedSpace_fibre (algebraMap O κ) h).1

/-- **The generic fibre of a normal model is smooth.** `RelPic.genericFibre`, the base change of
`𝒳` to the fraction field `FractionRing O`, is smooth: it is isomorphic to `X` base changed along
`K ≅ FractionRing O`, through `𝒳.generic`.
Proof: from `𝒳.generic`, `FractionRing.algEquiv` and `pullbackLeftPullbackSndIso`. -/
theorem NormalModel.smooth_genericFibre (𝒳 : X.NormalModel O) :
    Smooth (RelPic.genericFibre 𝒳.toSFT).π := by
  -- `O → FractionRing O` is `O → K` followed by the isomorphism `K ≅ FractionRing O`
  let e : K ≃ₐ[O] FractionRing O := (FractionRing.algEquiv O K).symm
  have hK : Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) =
      Spec.map (CommRingCat.ofHom (e : K →+* FractionRing O)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact e.toAlgHom.comp_algebraMap.symm
  -- the base change of `𝒳` along `O → K` is `X`, through `𝒳.generic`, so it is smooth
  have : Smooth (pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
    have h : 𝒳.generic.hom.left ≫ X.toOver.hom =
        pullback.snd 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
      Over.w 𝒳.generic.hom
    have : IsIso 𝒳.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.hom))
    rw [← h]
    infer_instance
  -- the generic fibre is the base change of that one along `K ≅ FractionRing O`
  change Smooth (pullback.snd 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))
  rw [hK, ← pullbackLeftPullbackSndIso_inv_snd_snd]
  infer_instance

/-- **The fibres of a normal model have dimension at most `1`.** For every point `t` of `Spec O`
the fibre of `𝒳` over `t` has dimension at most `1`: the generic fibre is the curve `X`, and the
special fibre has dimension `1` (`NormalModel.connectedSpace_fibre`, N8, along the residue
field). -/
theorem NormalModel.topologicalKrullDim_fiber_le [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (t : Spec (.of O)) :
    topologicalKrullDim (𝒳.toSFT.π.fiber t) ≤ 1 := by
  let φ := (Spec.preimage ((Spec (.of O)).fromSpecResidueField t)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = (Spec (.of O)).fromSpecResidueField t :=
    Spec.map_preimage _
  have hd : topologicalKrullDim (𝒳.fibre φ).X = 1 :=
    (NormalModel.injective_or_ker_eq_maximalIdeal φ).elim
      (𝒳.topologicalKrullDim_fibre_eq_one_of_injective φ)
      (fun h ↦ (𝒳.connectedSpace_fibre φ h).2)
  change topologicalKrullDim (pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom φ)) : Scheme) = 1 at hd
  rw [hφ] at hd
  exact hd.le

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
  obtain ⟨U, hp, hU⟩ := 𝒳.exists_open_smooth_specialFibre hred
  obtain ⟨s, hs⟩ := NormalModel.exists_section_of_smooth_closedFibre (U.ι ≫ 𝒳.sch.hom) hp hU
  exact ⟨⟨s ≫ U.ι, (Category.assoc _ _ _).trans hs⟩⟩

/-- **The Euler characteristic of the generic fibre of a normal model** is `1 − g`, where `g` is the
genus of the function field `F` of `X`: the base change of `𝒳` along `O → K` is `X` (through
`𝒳.generic`), and `χ(𝒪_X) = 1 − g` (`SmoothProjCurve.euler_eq_one_sub_genus`, N10). -/
theorem NormalModel.euler_genericFibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) :
    (RingSh.free (𝒳.toSFT.baseChange (Spec.map (CommRingCat.ofHom (algebraMap O K)))).X.𝒪
        Unit).euler (𝒳.toSFT.baseChange (Spec.map (CommRingCat.ofHom (algebraMap O K)))).π =
      1 - (TauCeti.genus K F : ℤ) := by
  let G := (genericFibre O).obj 𝒳.sch
  have hw : 𝒳.generic.hom.left ≫ X.toOver.hom = G.hom := Over.w 𝒳.generic.hom
  have : IsIso 𝒳.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.hom))
  have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have : Smooth G.hom := hw ▸ inferInstance
  have : IsProper G.hom := hw ▸ inferInstance
  have : GeometricallyIntegral G.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_horiz_isIso ⟨by rw [hw, Category.comp_id]⟩) inferInstance
  let C' : SmoothProjCurve K :=
    { toOver := G
      dim_eq_one := ((Scheme.homeoOfIso ((Over.forget _).mapIso 𝒳.generic)).isHomeomorph
        |>.topologicalKrullDim_eq).trans X.dim_eq_one }
  have hη' : Flat (ηX ≫ 𝒳.generic.inv).left ∧ Mono (ηX ≫ 𝒳.generic.inv).left := by
    have := hη.1
    have := hη.2
    rw [Over.comp_left]
    exact ⟨inferInstance, inferInstance⟩
  exact SmoothProjCurve.euler_eq_one_sub_genus C' (ηX ≫ 𝒳.generic.inv) hη' hF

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
N10) are `χ(𝒪_C)`.

Proof: from `ReducedCurve.euler_eq_one_sub_h1` and `SmoothProjCurve.euler_eq_one_sub_genus`. -/
theorem h1_eq_genus {κ : Type} [Field κ] [IsAlgClosed κ] (C : SmoothProjCurve κ) {L : Type}
    [Field L] [Algebra κ L] (ηX : SAV.spec κ L ⟶ C.toOver) (hη : Flat ηX.left ∧ Mono ηX.left) :
    ReducedCurve.h1 C.toSFT = TauCeti.genus κ L := by
  -- `L` is a function field of one variable over `κ`, and `κ` is algebraically closed in it.
  have hF : IsCurveFunctionField κ L :=
    isCurveFunctionField_of_isAlgClosed (C.isFunctionField_of_flat_mono ηX hη)
  have : AlgebraicGeometry.IsIntegral C.toSFT.X :=
    GeometricallyIntegral.isIntegral_of_subsingleton C.toOver.hom
  have h := ReducedCurve.euler_eq_one_sub_h1 (X := C.toSFT) C.dim_eq_one
  rw [C.euler_eq_one_sub_genus ηX hη hF] at h
  omega

/-- A proper Picard representative of a component, before any comparison with
the Jacobian of another model of its function field. -/
private theorem exists_component_rep {κ : Type} [Field κ] [IsAlgClosed κ]
    (C' : SmoothProjCurve κ) :
    ∃ (y : PicCore.star κ ⟶ C'.toSFT) (D : AGp (Sp κ))
      (P : PicCore.Lines C'.toSFT (PicCore.over D.alg)),
      PicCore.RepresentsZero C'.toSFT y D P ∧ D.AbVar ∧ ∀ z, C'.toSFT.π.rdim z = 1 := by
  have : IsIntegral C'.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton C'.toOver.hom
  obtain ⟨y⟩ := ReducedCurve.exists_star C'
  have hd (z : C'.toSFT.X) : C'.toSFT.π.rdim z = 1 := by
    exact_mod_cast (C'.toOver.hom.rdim_eq_dim z).trans C'.dim_eq_one
  have : Smooth C'.toSFT.π := C'.smooth
  have : IsProper C'.toSFT.π := C'.proper
  have : SmoothOfRelativeDimension 1 C'.toSFT.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨C'.smooth, hd⟩
  have : ConnectedSpace (C'.toSFT.π.fiber (closedPoint κ)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : IsProjective C'.toSFT.π := PeriodRelations.Proper.Curve.projective _ y.hom y.over
  obtain ⟨D, P, hproj, hconn, r⟩ := PicCore.Picard.exists_rep C'.toSFT y
  have hD : D.AbVar :=
    ⟨⟨JacobianExistence.smooth_of_representsZero r, hconn⟩, hproj⟩
  exact ⟨y, D, P, r, hD, hd⟩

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
  obtain ⟨e⟩ := C'.nonempty_iso_of_models C ηX' hη' ηX hη
  obtain ⟨y, D, P, r, hD, hd⟩ := exists_component_rep C'
  exact ⟨y, D, P, r, hD.proper, C.exists_picZeroIso_of_iso 𝒥C C'.toSFT hd e hD r⟩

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
  obtain ⟨α, hα⟩ := 𝒳.exists_generic_iso_of_representsZero 𝒥X r
  let 𝒜 : (ofTC 𝒥X.J).GoodModel O :=
    { sch := 𝒥.over
      proper := ‹IsProper 𝒥.alg.π›
      smooth := ‹Smooth 𝒥.alg.π›
      geometricallyConnected := ‹GeometricallyConnected 𝒥.alg.π›
      group := 𝒥.overGrp
      comm := 𝒥.overIsComm
      generic := α
      isMonHom_generic := hα }
  refine ⟨𝒜, Iso.refl 𝒥.over, ?_⟩
  change IsMonHom (𝟙 𝒥.over)
  infer_instance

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
  classical
  by_cases hui : ∃ i, u = v i
  · obtain ⟨i, rfl⟩ := hui
    exact hcomp i
  push Not at hui
  exfalso
  let w : Option V → ValuationSubring F := fun j => j.elim u v
  have hwinj : Function.Injective w := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (hui j)
    · exact absurd h.symm (hui i)
    · exact congrArg some (hinj h)
  have hw : ∀ j, (w j).comap (algebraMap K F) = O := fun j => j.rec hu hv
  have hwκ : ∀ j, letI := FundamentalInequality.residueAlgebra (hw j)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (w j)) := by
    rintro (_ | i)
    · exact hκu
    · exact 𝒳.isFunctionField_residueField ηX hη (hv i) (hcomp i).choose_spec
  have hwe : ∀ j, ∀ x : F, x ≠ 0 →
      ∃ c : K, (w j).valuation x = (w j).valuation (algebraMap K F c) :=
    fun j => j.rec heu he
  obtain ⟨𝒴, hcomp', hall'⟩ := NormalModel.exists_isComponentValuation_iff ηX hη hF w hw hwκ
  have hred : IsReduced (𝒴.fibre (algebraMap O (ResidueField O))).X := by
    refine 𝒴.isReduced_specialFibre ηX hη (fun ξ hξ => ?_) _ IsLocalRing.ker_residue
    obtain ⟨j, hj⟩ := hall' ξ hξ
    exact ⟨w j, hj, hwe j⟩
  obtain ⟨C, ν, hν, -, hηC⟩ :=
    𝒴.exists_normalization_of_components ηX hη hF hred w hwinj hw hcomp' hall'
  have hφ : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
    IsLocalRing.ker_residue
  obtain ⟨hc, hd⟩ := 𝒴.connectedSpace_fibre (algebraMap O (ResidueField O)) hφ
  have : IsProper 𝒴.toSFT.π := inferInstanceAs (IsProper 𝒴.sch.hom)
  have : IsProper (𝒴.fibre (algebraMap O (ResidueField O))).π := by
    dsimp [NormalModel.fibre, SFT.baseChange]
    infer_instance
  have : IsReduced (𝒴.fibre (algebraMap O (ResidueField O))).X := hred
  have : ConnectedSpace (𝒴.fibre (algebraMap O (ResidueField O))).X := hc
  have hle := ReducedCurve.sum_h1_le hd ν hν
  rw [𝒴.h1_specialFibre ηX hη hF hred, Fintype.sum_option] at hle
  have hC : ∀ j, ReducedCurve.h1 (C j).toSFT = (letI := FundamentalInequality.residueAlgebra (hw j)
      TauCeti.genus (ResidueField O) (ResidueField (w j))) := fun j => by
    let := FundamentalInequality.residueAlgebra (hw j)
    obtain ⟨ηv, hηv⟩ := hηC j
    exact h1_eq_genus (C j) ηv hηv
  simp only [hC] at hle
  have : (letI := FundamentalInequality.residueAlgebra hu
      TauCeti.genus (ResidueField O) (ResidueField u)) +
      ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
        TauCeti.genus (ResidueField O) (ResidueField (v i))) ≤ TauCeti.genus K F := hle
  omega

/-- **An automorphism `τ` of `F` over `K` induces an isomorphism `κ(u) ≃ κ(u ∘ τ)` over `κ(O)`,**
for a valuation `u` of `F` over `O`: `τ` maps the valuation ring of `u ∘ τ` onto that of `u`. -/
theorem nonempty_residueField_algEquiv_comap (τ : F ≃ₐ[K] F) {u : ValuationSubring F}
    (hu : u.comap (algebraMap K F) = O)
    (hu' : (u.comap (τ : F →+* F)).comap (algebraMap K F) = O) :
    letI := FundamentalInequality.residueAlgebra hu
    letI := FundamentalInequality.residueAlgebra hu'
    Nonempty (ResidueField u ≃ₐ[ResidueField O] ResidueField (u.comap (τ : F →+* F))) := by
  let := FundamentalInequality.residueAlgebra hu
  let := FundamentalInequality.residueAlgebra hu'
  let e : u.comap (τ : F →+* F) ≃+* u :=
    { toFun := fun x => ⟨τ x, x.2⟩
      invFun := fun y => ⟨τ.symm y, by
        change τ (τ.symm y) ∈ u
        rw [τ.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul τ _ _)
      map_add' := fun x y => Subtype.ext (map_add τ _ _) }
  refine ⟨(AlgEquiv.ofRingEquiv (f := ResidueField.mapEquiv e) fun r => ?_).symm⟩
  obtain ⟨o, rfl⟩ := residue_surjective r
  rw [FundamentalInequality.residueAlgebra_algebraMap_residue hu',
    FundamentalInequality.residueAlgebra_algebraMap_residue hu]
  exact congrArg (residue u) (Subtype.ext (τ.commutes o))

/-- If `u` has the same value group as its restriction to `K`, then so does `u ∘ τ`, for an
automorphism `τ` of `F` over `K`. -/
theorem exists_valuation_comap_eq (τ : F ≃ₐ[K] F) {u : ValuationSubring F}
    (he : ∀ x : F, x ≠ 0 → ∃ c : K, u.valuation x = u.valuation (algebraMap K F c))
    (x : F) (hx : x ≠ 0) :
    ∃ c : K, (u.comap (τ : F →+* F)).valuation x =
      (u.comap (τ : F →+* F)).valuation (algebraMap K F c) := by
  obtain ⟨c, hc⟩ := he (τ x) ((map_ne_zero τ).mpr hx)
  have h : (u.comap (τ : F →+* F)).valuation.IsEquiv (u.valuation.comap (τ : F →+* F)) := by
    refine Valuation.isEquiv_iff_val_le_one.mpr fun {y} => ?_
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
  refine ⟨c, h.eq_iff.mpr ?_⟩
  simpa using hc

/-- (S5 of step 5.) **Automorphisms permute the components.** Let `𝒳` be a normal model over a
henselian DVR with algebraically closed residue field whose components are exactly the centres of
the distinct valuations `v_j` (ramification index `1`, function fields of positive genus,
`Σ_j g(κ(v_j)) = g(F)`). Then every automorphism `τ` of `X` maps component valuations to component
valuations: this is the hypothesis `hV` of N5a (`NormalModel.exists_extend_aut`).

A component valuation `u` is some `v_j`. As `τ` is `K`-linear, `u ∘ τ_F` is a valuation over `O`
with ramification index `1` and residue field `κ`-isomorphic to `κ(u)`, of the same positive genus.
By the first missing step of #2313 (`NormalModel.exists_isComponentValuation_of_genus_pos`) it is a
component valuation. -/
theorem NormalModel.isComponentValuation_comap_aut [CharZero K] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (𝒳 : X.NormalModel O)
    (ηX : SAV.spec K F ⟶ X.toOver) (hη : Flat ηX.left ∧ Mono ηX.left)
    (hF : IsCurveFunctionField K F) {V : Type} [Fintype V] (v : V → ValuationSubring F)
    (hinj : Function.Injective v) (hv : ∀ i, (v i).comap (algebraMap K F) = O)
    (he : ∀ i, ∀ x : F, x ≠ 0 → ∃ c : K, (v i).valuation x = (v i).valuation (algebraMap K F c))
    (hκ : ∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.IsFunctionField (ResidueField O) (ResidueField (v i)))
    (hpos : ∀ i, 0 < (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))))
    (hsum : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField O) (ResidueField (v i))) = TauCeti.genus K F)
    (hcomp : ∀ i, ∃ ζ, 𝒳.IsComponentValuation ηX (v i) ζ)
    (hall : ∀ ζ, 𝒳.IsComponentPoint ζ → ∃ i, 𝒳.IsComponentValuation ηX (v i) ζ)
    (τ : Aut X.toOver) (τF : F ≃ₐ[K] F) (hτ : ηX ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ ηX) :
    ∀ u ξ, 𝒳.IsComponentValuation ηX u ξ →
      ∃ ξ', 𝒳.IsComponentValuation ηX (u.comap (τF : F →+* F)) ξ' := by
  intro u ξ hu
  -- `u` is one of the `v_i`
  obtain ⟨i, hi⟩ := hall ξ hu.1
  obtain rfl : u = v i := hi.eq 𝒳 hu
  have hv' : ((v i).comap (τF : F →+* F)).comap (algebraMap K F) = O := by
    rw [ValuationSubring.comap_comap, ← hv i]
    exact congrArg (v i).comap (RingHom.ext τF.commutes)
  let := FundamentalInequality.residueAlgebra (hv i)
  let := FundamentalInequality.residueAlgebra hv'
  obtain ⟨e⟩ := nonempty_residueField_algEquiv_comap τF (hv i) hv'
  have hg : TauCeti.genus (ResidueField O) (ResidueField (v i)) =
      TauCeti.genus (ResidueField O) (ResidueField ((v i).comap (τF : F →+* F))) :=
    (JacobianGenus.genus_eq_tauCeti_of_algEquiv .refl).symm.trans
      (JacobianGenus.genus_eq_tauCeti_of_algEquiv e)
  exact 𝒳.exists_isComponentValuation_of_genus_pos ηX hη hF v hinj hv he hsum hcomp hall _ hv'
    (exists_valuation_comap_eq τF (he i))
    (SpecialFibreStalk.isFunctionField_of_algEquiv e (hκ i)) (hg ▸ hpos i)

/-- (S8 and S10 of step 5.) **The comparisons `θ` and `e`, and the special fibre of `τ_*`.**
Assume the setting of `NormalModel.action_specialFibre`: `𝒳` is a normal model whose components
are the `v_j` (`e = 1`, positive genus, `Σ_j g(κ(v_j)) = g(F)`), `(𝒥, P)` represents its
rigidified relative `Pic⁰` along the section `s`, `𝒜` is a good model of `J`, and `(𝒥_κ, P₀)`
represents `Pic⁰` of `𝒳_κ` at `x`. Then there are isomorphisms of group schemes `θ : 𝒜 ≅ 𝒥` and
`e : 𝒥 ×_O κ ≅ 𝒥_κ` such that, for every finite extension `L` of `K`, valuation subring `O' ⊆ L`
over `O` (a DVR), `ρ' : O' → κ` over the residue map, `L`-point `y` and automorphism `τ_L` of `X_L`
extending to an automorphism `T` of `𝒳 ⊗_O O'`: if `α` is the special fibre of `T⁻¹` and `a`
classifies the normalized pullback of `P₀` along `α` (S7), then the special fibre of the extension
of `τ_{L,*}` is `a` (`specialEnd`).

**`𝒥` is an abelian scheme.** The special fibre `𝒳_κ` is reduced, as every component has `e = 1`,
and `h¹(𝒳_κ) = g(F) = Σ_j g(κ(v_j))` (`hsum`), so it is a tree of smooth curves and its `Pic⁰`,
which is `𝒥_κ` by `r₀`, is a direct factor of the product of the Jacobians of the components
(`ReducedCurve.exists_picZero_splitting`, #2231). So `𝒥_κ` is proper (`AGp.isProper_of_sum_eq_id`),
hence `𝒥` is proper (N3); it is smooth with connected fibres by P1′. Without `hsum` the statement is
false: representing `Pic⁰` does not make `𝒥` proper. For `y² = x⁵ − t¹⁰` over `ℂ[[t]]` the Jacobian
has good reduction, but `𝒥_κ` is the generalized Jacobian of the cuspidal curve `y² = x⁵`, which is
unipotent, so `𝒜` and `𝒥` are not isomorphic (riccardobrasca on #2458).

**The choices.** They are made once, over `O`, before `L` and `τ_L` are given; that is why the
statement holds for all of them at once.
* `θ` is the unique extension to the good models `𝒜` and `𝒥` (homomorphisms of abelian schemes
  extend uniquely, BLR 1.2/8) of the
  isomorphism `J ≅ 𝒥_K` of Albanese varieties under which the Abel–Jacobi map of `X` at the
  generic point `s_K` of the section is the map classifying the normalized family `𝒪(z − s_K)`
  (`isAbelianVariety_albanese` of `PicCore`, `AbelJacobiSystem.isAlbanese`). This identification
  is unique, as Albanese varieties are unique up to unique isomorphism.
* `e` is the comparison under which the base change of `P` to `𝒳_κ`, normalized along `x`, is
  `P₀`; it is unique by the universal property of `P₀`.

**Why the compatibility follows.** Base change of `θ` to `L` is the identification for `X_L` at
the image of `s_K` (`AbelJacobiSystem.abelJacobi_baseChange` and uniqueness of Albanese
identifications), so it does not depend on `L` beyond base change. Under it `τ_{L,*}` is the map
classifying the normalized `(τ_L⁻¹)^* P_L` (roed-math on #2313: `α(τx) = (τ⁻¹)^* α(x) + const`).
Its unique extension to `𝒥 ⊗ O'` is the map classifying the normalized `(T⁻¹)^* P_{O'}`, as both
are homomorphisms of abelian schemes with the same generic fibre. Its fibre along `ρ'` classifies
the pullback of `P_κ` along `α`, normalized along the image of `s`; the classifying map does not
depend on the normalization point (two normalizations differ by a line bundle from the base), so
through `e` it is `a`. The first version of step 5 took `θ` and `e` as arbitrary inputs, for which
this fails (riccardobrasca on #2321).

The proof below uses the genus equality to prove properness, then applies
`PicardComparison.exists_comparisons`. The relative action is constructed by applying
`r.universal` to the parameter scheme over the extension ring, viewed over the original base.
This gives both fibre identities at once (`PicardComparison.on_both`). -/
theorem NormalModel.exists_comparisons [CharZero K] [IsDiscreteValuationRing O]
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
      (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))) P₀) :
    ∃ (θ : 𝒜.sch ≅ 𝒥.over)
      (e : (Over.pullback (Spec.map (CommRingCat.ofHom (residue O)))).obj 𝒥.over ≅
        (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))).over),
      IsMonHom θ.hom ∧ IsMonHom e.hom ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (O' : ValuationSubring L)
        (hO' : O'.comap (algebraMap K L) = O) [IsDiscreteValuationRing O']
        (ρ' : O' →+* ResidueField O)
        (hρ' : ρ'.comp (comapRingHom (algebraMap K L) hO') = residue O)
        (h7 : IsIntegral (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))) ∧
          OAI.NumericalDimensionOne.StalkwiseNormal (pullback 𝒳.sch.hom
            (Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hO')))))
        (y : X.Point L) (τL : Aut (X.baseChange L)) (T : Aut (𝒳.baseChange hO' h7).sch),
        (genericFibre O').map T.hom ≫ (𝒳.baseChange hO' h7).generic.hom =
          (𝒳.baseChange hO' h7).generic.hom ≫ τL.hom →
        ∀ (α : RelPic.specialFibre 𝒳.toSFT ⟶ RelPic.specialFibre 𝒳.toSFT) [IsIso α],
          α.hom ≫ 𝒳.specialFibreToBaseChange hO' ρ' hρ' =
            𝒳.specialFibreToBaseChange hO' ρ' hρ' ≫ T.inv.left →
        ∀ a : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
            𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))),
          PicCore.specializeLine _ (PicCore.toOver a.alg) P₀ =
            PicCore.normalize x (PicCore.restrictLine α P₀) →
          specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (𝒥X.autAction L y τL)) =
            a.asOver := by
  classical
  -- Once the automorphism extends, only the genus equality enters the comparison.
  clear hpos hκ hg
  have he' : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ u, 𝒳.IsComponentValuation ηX u ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, u.valuation x = u.valuation (algebraMap K F c) := fun ξ hξ => by
    obtain ⟨i, hi⟩ := hall ξ hξ
    exact ⟨v i, hi, he i⟩
  have hφ : RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
    IsLocalRing.ker_residue
  have hred := 𝒳.isReduced_specialFibre ηX hη he' (algebraMap O (ResidueField O)) hφ
  obtain ⟨hc, hd⟩ := 𝒳.connectedSpace_fibre (algebraMap O (ResidueField O)) hφ
  obtain ⟨C', ν, hν, -, hηv⟩ :=
    𝒳.exists_normalization_of_components ηX hη hF hred v hinj hv hcomp hall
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
  have : Smooth 𝒥.alg.π := r.smooth 𝒳.topologicalKrullDim_fiber_le
  have : GeometricallyConnected 𝒥.alg.π := r.geometricallyConnected
  -- Step 4, second half: the splitting of `Pic⁰` of the special fibre (#2231).
  have : IsProper (𝒳.fibre (algebraMap O (ResidueField O))).π := by
    dsimp [NormalModel.fibre, SFT.baseChange]
    infer_instance
  have : IsReduced (𝒳.fibre (algebraMap O (ResidueField O))).X := hred
  have : ConnectedSpace (𝒳.fibre (algebraMap O (ResidueField O))).X := hc
  choose y Dv Pv rv hDv _ using fun j ↦ exists_component_rep (C' j)
  obtain ⟨φ', ψ', -, -, -, hsum', -⟩ :=
    ReducedCurve.exists_picZero_splitting hd ν hν hh r₀ y Dv Pv rv
  -- So the special fibre of `𝒥` is proper, hence `𝒥` is proper (N3), and a good model.
  have : IsProper 𝒥.alg.π := Standard.isProper_of_isProper_specialFibre 𝒥.alg 𝒥.zeroHom
    (residue O) IsLocalRing.ker_residue
    (AGp.isProper_of_sum_eq_id φ' ψ' hsum' (fun j ↦ (hDv j).proper))
  exact PicardComparison.exists_comparisons 𝒳 𝒥X r 𝒜 r₀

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

Proof (`Standard/CompactTypeAction.lean`, checked by roed-math on #2313). The comparisons `θ`
and `e` are those of `NormalModel.exists_comparisons` (S8, S10). For finitely many `τ_s`: they and
a point are defined over a finite `L ⊆ Ω` (S1), `O' = W ∩ L` is a henselian DVR with residue field
`κ` (S2), `𝒳 ⊗_O O'` is a normal model of `X_L` (N7, S3) whose components are the `w_j ∩ F_L`
(S4), the `τ_{s,L}` permute them (S5) and extend to `T_s` (N5a). The special fibre `α_s` of `T_s⁻¹`
fixes `ν_i` (S6), and `a_s` classifies the normalized pullback of `P₀` along `α_s` (S7). By S8 the
special fibre of `τ_{s,L,*}` is `a_s`; as `ν_L = Σ_s τ_{s,L,*}` and special fibres commute with
base change and sums, `A = Σ_s a_s`. By #2231 (`hfun`) each `a_s` is the identity on the `i`-th
factor. For infinitely many `τ_s` both sides are `0` (`action_of_infinite`). -/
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
  obtain ⟨θ, e, hθ, heM, hcmp⟩ :=
    𝒳.exists_comparisons 𝒥X ηX hη hF hg v hinj hv he hκ hpos hsum hcomp hall r 𝒜 r₀
  refine ⟨θ, e, hθ, heM, ?_⟩
  intro Ω _ _ _ W hW FΩ _ _ _ _ _ _ hFΩ hgen ηΩ hηΩ hηΩη w hwv hwW M τ τF hτ i hfix htriv y₀ νE
    hνE Ν hΝ A hA
  rcases finite_or_infinite M with hM | hM
  swap
  · exact action_of_infinite 𝒥X hF ηX hη hg 𝒜 θ e M τ y₀ νE hνE Ν hΝ A hA (φ i) (ψ i)
  -- S1: a common field of definition `L`, and the function field of `X_L`.
  have h1 := exists_common_descent hF ηX hη hg τ
  obtain ⟨L, hL, y, τL, hτL⟩ := h1
  have h1' := exists_functionField_descent hF ηX hη hFΩ hgen ηΩ hηΩ hηΩη L τ τF hτ τL hτL
  obtain ⟨FL, _, _, _, _, ηL, τFL, hηL1, hηL2, hFL, hLFL, hFFL, hηLX, -, hτFL⟩ := h1'
  -- S2: `O' = W ∩ L`.
  have hO' : (W.comap (algebraMap L Ω)).comap (algebraMap K L) = O := by
    rw [← hW]
    rfl
  have h2 := comap_finite_facts (L := L) hO'
  obtain ⟨_, _, _, hsep, ρ', hρ'⟩ := h2
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  -- S3: `𝒳' = 𝒳 ⊗_O O'` is a normal model of `X_L` (N7).
  have he' : ∀ ξ, 𝒳.IsComponentPoint ξ → ∃ u, 𝒳.IsComponentValuation ηX u ξ ∧
      ∀ x : F, x ≠ 0 → ∃ c : K, u.valuation x = u.valuation (algebraMap K F c) := fun ξ hξ => by
    obtain ⟨j, hj⟩ := hall ξ hξ
    exact ⟨v j, hj, he j⟩
  have h7 := 𝒳.isIntegral_stalkwiseNormal_baseChange ηX hη he' hO' hsep
  -- S4: the components of `𝒳'` are the `w_j ∩ F_L`.
  have h4 := 𝒳.components_baseChange ηX hη hF v hinj hv he hκ hpos hsum hcomp hall W w hwv hwW L
    hO' h7 ηL ⟨hηL1, hηL2⟩ hFL hLFL hFFL hηLX
  obtain ⟨hv', hinj', he'', hκ', hpos', hsum', hcomp', hall'⟩ := h4
  -- For each `s`: `τ_{s,L}` extends to an automorphism `T` of `𝒳'` (S5, N5a); the special fibre
  -- `α` of `T⁻¹` fixes the `i`-th normalization (S6); `a_s` classifies the normalized pullback of
  -- `P₀` along `α` (S7); it is the special fibre of `τ_{s,L,*}` (S8) and, by #2231, the identity on
  -- the `i`-th factor. (Each `s` is treated on its own: `choose` over the automorphisms `T_s`
  -- of `𝒳'` takes more than 20 GB of memory.)
  have hper : ∀ s, ∃ a : 𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))),
      specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (𝒥X.autAction L y (τL s))) =
        a.asOver ∧ a ≫ φ i = φ i ∧ ψ i ≫ a = ψ i := fun s => by
    have h5 := (𝒳.baseChange hO' h7).exists_extend_aut ηL ⟨hηL1, hηL2⟩ hFL (τL s) (τFL s)
      (hτFL s).1 ((𝒳.baseChange hO' h7).isComponentValuation_comap_aut ηL ⟨hηL1, hηL2⟩ hFL _
        hinj' hv' he'' hκ' hpos' hsum' hcomp' hall' (τL s) (τFL s) (hτFL s).1)
    obtain ⟨T, hT⟩ := h5
    have h6 := 𝒳.exists_specialFibre_aut ηX hη v he hcomp hall ν hν hνv hO' h7 ρ' hρ' ηL
      ⟨hηL1, hηL2⟩ hηLX (τL s) (τFL s) (hτFL s).1 T hT hFFL (τF s : FΩ →+* FΩ) (hτFL s).2 i
      (w i) (hwv i) (hfix s) (htriv s)
    obtain ⟨α, hαiso, hνα, hαc⟩ := h6
    have := hαiso
    have hcl := exists_classifying r₀ α
    obtain ⟨a, ha⟩ := hcl
    exact ⟨a, hcmp L (W.comap (algebraMap L Ω)) hO' ρ' hρ' h7 y (τL s) T hT α hαc a ha,
      hfun α a i ha hνα⟩
  obtain ⟨a, ha⟩ : ∃ a : M → (𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      𝒥.baseChange (Spec.map (CommRingCat.ofHom (residue O)))),
      ∀ s, specialEnd 𝒥X 𝒜 θ e hO' ρ' hρ' (AbelianVariety.End.toHom (𝒥X.autAction L y (τL s))) =
        (a s).asOver ∧ a s ≫ φ i = φ i ∧ ψ i ≫ a s = ψ i :=
    ⟨fun s => (hper s).choose, fun s => (hper s).choose_spec⟩
  have hcmp' := fun s => (ha s).1
  have hfa := fun s => (ha s).2
  -- `A = Σ_s a_s`.
  have := hθ
  have := heM
  have := Fintype.ofFinite M
  have h3 := baseChange_eq_sum_autAction 𝒥X L τ τL hτL y₀ y νE hνE
  have hG1 := specialEnd_baseChange 𝒥X 𝒜 θ e hO' ρ' hρ' νE Ν hΝ
  have hG2 := specialEnd_sum 𝒥X 𝒜 θ e hO' ρ' hρ' Finset.univ
    (fun s => 𝒥X.autAction L y (τL s))
  have hAs : A = ∑ s, a s := by
    apply AGp.asOver_injective
    rw [AGp.asOver_sum, hA, ← hG1, h3, hG2]
    exact Finset.prod_congr rfl fun s _ => hcmp' s
  subst hAs
  constructor
  · apply AGp.asOver_injective
    rw [AGp.asOver_comp, AGp.asOver_sum, AGp.asOver_nsmul, Standard.finsetProd_comp_monObj,
      Finset.prod_congr rfl fun s _ => by rw [← AGp.asOver_comp, (hfa s).1], Finset.prod_const,
      Finset.card_univ, Nat.card_eq_fintype_card]
  · apply AGp.asOver_injective
    rw [AGp.asOver_comp, AGp.asOver_sum, AGp.asOver_nsmul, Standard.comp_finsetProd_monObj,
      Finset.prod_congr rfl fun s _ => by rw [← AGp.asOver_comp, (hfa s).2], Finset.prod_const,
      Finset.card_univ, Nat.card_eq_fintype_card]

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
