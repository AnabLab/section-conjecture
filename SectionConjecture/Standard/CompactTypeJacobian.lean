import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.GoodModelUnramifiedDescent
import SectionConjecture.Standard.StrictHenselianUnramified
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.Foundations.DeckAction
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# The special fibre of a Jacobian with compact-type reduction (S1 of Lemma 4.1, strong form)

Step (a)+(d) of the split of #1977 (`splitlocal.tex` l.146–151). The draft computes the stable
reduction of the curves `D_{χ,n}` through type-II valuations of their function fields over `ℂ_p`
(§3, `metrodisks.tex`, and D4). This file has the model-free result that turns such valuations
into good reduction of the Jacobian, together with homomorphisms between the
geometric special fibre and the Jacobians of the residue curves:

`exists_goodModel_specialFibre_splitting`: let `D` be a curve over `K₀ ⊆ E ⊆ ℂ_p` of genus at
least `2`, and `w_i` distinct valuations of its function field `F` over `ℂ_p`, each defined over
`E`, whose residue fields are function fields over `κ = 𝔽̄_p` with `Σ g(κ(w_i)) = g(D)`. Given
curves `C_i` over `κ̄_E` with function fields `κ(w_i)`, the Jacobian of `D_E` has a good model
`𝒜` over `O_E` with homomorphisms `φ_i : 𝒜₀ → J(C_i)` and `ψ_i : J(C_i) → 𝒜₀` such that
`Σ_i ψ_i φ_i = 1`. If an endomorphism of `J` over `K₀` is, over `ℂ_p`, a sum of `m` automorphisms
of `D_{ℂ_p}` that fix `w_i` and act trivially on `κ(w_i)`, then its extension to `𝒜` acts on the
`i`-th factor as multiplication by `m`, on both sides.

It replaces the earlier form of S1 (#1233), which identified only the groups of points of the
special fibre. That gave no homomorphisms `φ_i`, `ψ_i`, and #1977 needs them.

Searched Mathlib, TauCeti and openai/math. TauCeti has bare models of curves over a discrete
valuation ring, node algebras and numerical types of special fibres. openai/math has Picard
schemes and Néron models over curves over finite fields (`FunctionFieldBSD`). None of them has
semistable curves, their Picard schemes, or Néron models of Jacobians over a discrete valuation
ring.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry CpExt
open OAI.NumberTheory.Transcendence
open scoped MonObj CategoryTheory.Obj

variable {p : ℕ} [Fact p.Prime]

section CompactType

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]]
  {K₀ : IntermediateField k ℂ_[p]} (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
  [Algebra K₀ E] [IsScalarTower K₀ E ℂ_[p]]
  {D : SmoothProjCurve K₀} (𝒥 : D.AbelJacobiSystem)
  {FK : Type} [Field FK] [Algebra K₀ FK] (hFK : IsCurveFunctionField K₀ FK)
  (ηK : SAV.spec K₀ FK ⟶ D.toOver) (hηK : Flat ηK.left ∧ Mono ηK.left)
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K₀ FK F]
  (hF : IsCurveFunctionField ℂ_[p] F)
  (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FK F)) = ⊤)
  (ηΩ : SAV.spec ℂ_[p] F ⟶ D.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
  (hηΩη : ηΩ.left ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
  {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
  (hFE : Set.range (algebraMap FE F) =
    (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
  {I : Type} [Fintype I] (w : I → ValuationSubring F) (hinj : Function.Injective w)
  (hw : ∀ i, (w i).comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ : ∀ i, letI := residueAlgebra (hw i)
    TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField (w i)))
  (hgenus : ∑ i, (letI := residueAlgebra (hw i)
    TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))) =
      TauCeti.genus ℂ_[p] F)
  (hg : 2 ≤ TauCeti.genus ℂ_[p] F)
  (hdef : ∀ i, IsDefinedOver E FE (w i) (hw i))
  (j : AlgebraicClosure (ResidueField (intSubring p E)) →+* ResidueField (PadicComplexInt p))
  (hj : j.comp (specialGeometric (intSubring p E)) =
    residueMap (comap_padicComplexInt_intSubring E))
  (C : I → SmoothProjCurve (AlgebraicClosure (ResidueField (intSubring p E))))
  (𝒥C : ∀ i, (C i).AbelJacobiSystem)
  (ηC : ∀ i, letI := residueAlgebra (hw i)
    letI : Algebra (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) :=
      ((algebraMap (ResidueField (PadicComplexInt p)) (ResidueField (w i))).comp j).toAlgebra
    SAV.spec (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) ⟶
      (C i).toOver)
  (hηC : ∀ i, Flat (ηC i).left ∧ Mono (ηC i).left)

include hj in
/-- **Standard result.** (The strictly henselian unramified extension; first step of the split
of S1, #1977.) Let `E ⊆ ℂ_p` be finite over `k`, and `j : κ̄_E → κ` an embedding over the residue
field of `O_E`. Then there is an algebraic extension `T ⊆ ℂ_p` of `E` (the maximal unramified
extension `E^{ur}` of `E` in `ℂ_p`) such that `O_T = O_{ℂ_p} ∩ T` is a henselian discrete
valuation ring with separably closed residue field, unramified over `O_E` (every value on `T^×` is
a value on `E^×`, and the residue extension is separable), together with a geometric point
`ρ : O_T → κ̄_E` over the special point of `O_E` such that `j ∘ ρ` is the residue map of `O_T`.

Reference: J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Ch. III, §5 (the maximal unramified
extension, whose residue field is the separable closure of the residue field of `E`, and whose
value group is that of `E`).

Proof. `T` is `E` adjoined with the roots of unity of order prime to `p`
(`CpExt.unramifiedClosure`). Its value group is that of `E`, so `O_T` is a discrete valuation ring;
`O_T` is henselian as the union of the complete rings `O_{E'}`, `E'/E` finite. The nonzero elements
of the residue field `κ` of `ℂ_p` are roots of unity of order prime to `p` and lift to `T`, so
`κ(O_T) = κ` is algebraically closed, and separable over `κ_E` (`StrictHenselianUnramified.lean`).
For the same reason `j` is an isomorphism, and `ρ` is `j⁻¹` composed with the residue map. -/
theorem exists_strictHenselian_unramified :
    ∃ (T : IntermediateField k ℂ_[p]) (_ : Algebra E T) (_ : IsScalarTower E T ℂ_[p]),
      Algebra.IsAlgebraic E T ∧ IsDiscreteValuationRing (intSubring p T) ∧
      HenselianLocalRing (intSubring p T) ∧ IsSepClosed (ResidueField (intSubring p T)) ∧
      (∀ t : T, t ≠ 0 → ∃ c : E,
        (intSubring p T).valuation t = (intSubring p T).valuation (algebraMap E T c)) ∧
      ∃ hT : (intSubring p T).comap (algebraMap E T) = intSubring p E,
        (letI := FundamentalInequality.residueAlgebra hT;
          Algebra.IsSeparable (ResidueField (intSubring p E)) (ResidueField (intSubring p T))) ∧
        ∃ ρ : intSubring p T →+* AlgebraicClosure (ResidueField (intSubring p E)),
          ρ.comp (integralMap hT) = specialGeometric (intSubring p E) ∧
            j.comp ρ = residueMap (comap_padicComplexInt_intSubring T) := by
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : IsScalarTower ℚ_[p] E ℂ_[p] := ⟨fun a b x ↦ by
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ_[p] k E, map_mul, mul_assoc,
      ← IsScalarTower.algebraMap_apply k E ℂ_[p], ← IsScalarTower.algebraMap_apply ℚ_[p] k ℂ_[p]]⟩
  -- `T = E^{ur}`, whose valuation ring maps onto the residue field of `ℂ_p`
  let T : IntermediateField k ℂ_[p] := (unramifiedClosure p E).restrictScalars k
  let iT : Algebra E (unramifiedClosure p E) := inferInstance
  have hiT : IsScalarTower E (unramifiedClosure p E) ℂ_[p] := inferInstance
  let _ : Algebra E T := iT
  have _ : IsScalarTower E T ℂ_[p] := hiT
  have halg : Algebra.IsAlgebraic E T := isAlgebraic_unramifiedClosure p
  have hT : (intSubring p T).comap (algebraMap E T) = intSubring p E := rfl
  have hr : Function.Surjective (residueMap (comap_padicComplexInt_intSubring T)) :=
    surjective_residueMap_unramifiedClosure p
  -- `κ(O_T) = κ`
  have := FundamentalInequality.isLocalHom_toMap (comap_padicComplexInt_intSubring T)
  let e : ResidueField (intSubring p T) →+* ResidueField (PadicComplexInt p) :=
    ResidueField.map (FundamentalInequality.toMap (comap_padicComplexInt_intSubring T))
  have he : Function.Bijective e := ⟨e.injective, fun c ↦ by
    obtain ⟨x, hx⟩ := hr c
    exact ⟨residue _ x, hx⟩⟩
  -- `j` is an isomorphism, as `κ` is algebraic over every subfield
  let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
    (ResidueField (PadicComplexInt p)) := j.toAlgebra
  have := isSeparable_residueField_padicComplexInt p
    (κ := AlgebraicClosure (ResidueField (intSubring p E)))
  have hjb : Function.Bijective j := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let j' := RingEquiv.ofBijective j hjb
  refine ⟨T, inferInstance, inferInstance, halg, isDiscreteValuationRing_unramifiedClosure p,
    henselianLocalRing_of_isAlgebraic p (unramifiedClosure p E), ?_, fun t ht ↦ ?_, hT, ?_,
    (j'.symm : ResidueField (PadicComplexInt p) →+* _).comp
      (residueMap (comap_padicComplexInt_intSubring T)), ?_, ?_⟩
  · have := IsAlgClosed.of_ringEquiv _ (ResidueField (intSubring p T))
      (RingEquiv.ofBijective e he).symm
    infer_instance
  · obtain ⟨c, hc⟩ := exists_norm_eq_of_mem_unramifiedClosure p (F := E) t.2
      (fun h ↦ ht (Subtype.ext h))
    exact ⟨c, valuation_intSubring_eq_of_norm_eq p hc.symm⟩
  · let _ := FundamentalInequality.residueAlgebra hT
    let _ : Algebra (ResidueField (intSubring p E)) (ResidueField (PadicComplexInt p)) :=
      (e.comp (algebraMap _ (ResidueField (intSubring p T)))).toAlgebra
    have := isSeparable_residueField_padicComplexInt p (κ := ResidueField (intSubring p E))
    exact Algebra.IsSeparable.of_algHom _ _
      ({ e with commutes' := fun _ ↦ rfl } : ResidueField (intSubring p T) →ₐ[
        ResidueField (intSubring p E)] ResidueField (PadicComplexInt p))
  · refine RingHom.ext fun x ↦ hjb.1 ?_
    exact (j'.apply_symm_apply _).trans (RingHom.congr_fun hj x).symm
  · exact RingHom.ext fun x ↦ j'.apply_symm_apply _

variable (T : IntermediateField k ℂ_[p]) [Algebra E T] [IsScalarTower E T ℂ_[p]]
  [Algebra.IsAlgebraic E T] [IsDiscreteValuationRing (intSubring p T)]
  [HenselianLocalRing (intSubring p T)]
  (hsc : IsSepClosed (ResidueField (intSubring p T)))
  (hun : ∀ t : T, t ≠ 0 → ∃ c : E,
    (intSubring p T).valuation t = (intSubring p T).valuation (algebraMap E T c))
  (ρ : intSubring p T →+* AlgebraicClosure (ResidueField (intSubring p E)))
  (hjρ : j.comp ρ = residueMap (comap_padicComplexInt_intSubring T))

include hFK hηK hF hgen hηΩ hηΩη hFE hinj hκ hgenus hg hdef hηC hsc hun hjρ in
/-- S1 over a strictly henselian base: the main step of the split of S1 (#1977). Assume the
hypotheses of `exists_goodModel_specialFibre_splitting`. Let moreover `T ⊆ ℂ_p` be an algebraic
extension of `E` whose valuation ring `O_T` is a henselian discrete valuation ring with separably
closed residue field, unramified over `O_E` (every value on `T^×` is a value on `E^×`), and
`ρ : O_T → κ̄_E` such that `j ∘ ρ` is the residue map of `O_T`. Then the conclusion of S1 holds over
`O_T`, with the fibre `𝒜_ρ` of `𝒜` at `ρ` in place of `𝒜₀`: `J_T` has a good model `𝒜` over `O_T`,
with homomorphisms `φ_i : 𝒜_ρ → J(C_i)` and `ψ_i : J(C_i) → 𝒜_ρ` such that `Σ_i ψ_i φ_i = 1`, and
the extension of `ν_T` to `𝒜` acts on the `i`-th factor as multiplication by `|M|`, on both sides.

Proof, by normal models (route checked by roed-math on #1977). The cited theorems cover the single
steps, not the combined statement.
1. The valuations `v_i = w_i ∩ F_T` of the function field `F_T` of `D_T` have ramification index
   `1` over `O_T` (first condition of `IsDefinedOver`, and `hun`), and they are distinct (`hinj`:
   `w_i` is determined by `v_i`).
2. There is a normal projective model `𝒳` of `D_T` over `O_T` whose components are the centres of
   the `v_i` of positive genus (`SmoothProjCurve.exists_normalModel_isComponentValuation`,
   `NormalModel.exists_join`, `NormalModel.exists_contract`). Its special fibre is reduced
   (`NormalModel.isReduced_specialFibre`), so it has a smooth point, which lifts to a section as
   `O_T` is henselian with separably closed residue field (EGA IV₄, 18.5.17).
3. `Pic⁰_{𝒳/O_T}` is represented by a separated group scheme `𝒥` with generic fibre `J_T`
   (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §8.2, Theorem 2, and
   §9.3, Theorem 1; the goals of #1937).
4. The Euler characteristic of `𝒪` is constant in the flat family `𝒳` (`euler_specialFibre_eq`),
   so `h¹(𝒳_s) = g(D) = Σ_i g(C_i)`. By `ReducedCurve.sum_h1_le` the special fibre has abelian
   `Pic⁰`, and `ReducedCurve.exists_picZero_splitting` gives `φ_i`, `ψ_i` on
   `𝒥_s = Pic⁰(𝒳_s)`. `𝒥_s` is proper, so `𝒥` is proper (`isProper_of_isProper_specialFibre`),
   hence an abelian scheme: the good model `𝒜`.
5. Each `τ_s` is defined over a finite extension `T'` of `T` (`SmoothProjCurve.exists_aut_descent`).
   `T'/T` is totally ramified, so each `v_i` has a unique extension to `F_{T'}`, and `𝒳 ⊗ O_{T'}`
   is normal (Serre's criterion). `τ_s` extends to it (`NormalModel.exists_extend_aut`), maps each
   component of positive genus to itself as it fixes `w_i`, and acts trivially on `C_i`. The
   functoriality in `ReducedCurve.exists_picZero_splitting` and the uniqueness of extensions of
   homomorphisms (`GoodModel.existsUnique_isExtension`) give the action of `Ν`.

This needs further decomposition: steps 2–5 use the goals of #2175 and #1937; the glue in steps 1,
2 and 5 still has to be stated. -/
theorem exists_goodModel_specialFibre_splitting_of_strictHenselian :
    ∃ (𝒜 : (ofTC ((𝒥.J.baseChange E).baseChange T)).GoodModel (intSubring p T))
      (φ : ∀ i, (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒜.sch ⟶
        (ofTC (𝒥C i).J).sch)
      (ψ : ∀ i, (ofTC (𝒥C i).J).sch ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒜.sch),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ ∏ i, (φ i ≫ ψ i) = 𝟙 _ ∧
      ∀ (M : Type) (τ : M → Aut (D.baseChange ℂ_[p])) (τF : M → F ≃ₐ[ℂ_[p]] F),
        (∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ) →
        ∀ i, (∀ s, (w i).comap (τF s : F →+* F) = w i) →
          (∀ s, ∀ x ∈ w i, (w i).valuation (τF s x - x) < 1) →
          ∀ (y₀ : D.Point ℂ_[p]) (ν : AbelianVariety.End 𝒥.J),
            AbelianVariety.End.baseChange 𝒥.J ℂ_[p] ν = ∑ᶠ s, 𝒥.autAction ℂ_[p] y₀ (τ s) →
            ∀ Ν : 𝒜.sch ⟶ 𝒜.sch,
              𝒜.IsExtension 𝒜 (AbelianVariety.Hom.baseChange
                (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) T) Ν →
              (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).map Ν ≫ φ i =
                  φ i ^ Nat.card M ∧
                ψ i ≫ (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).map Ν =
                  ψ i ^ Nat.card M := by
  sorry

/-- Composition distributes over finite products in a commutative monoid object. -/
private theorem comp_finsetProd_monObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y M : C} [MonObj M] [IsCommMonObj M] {I : Type*} (s : Finset I)
    (u : Y ⟶ X) (v : I → (X ⟶ M)) : u ≫ ∏ i ∈ s, v i = ∏ i ∈ s, (u ≫ v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.comp_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]

/-- A monoid morphism commutes with finite products of morphisms into its source. -/
private theorem finsetProd_comp_monObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X M N : C} [MonObj M] [IsCommMonObj M] [MonObj N] [IsCommMonObj N]
    {I : Type*} (s : Finset I) (v : I → (X ⟶ M)) (u : M ⟶ N) [IsMonHom u] :
    (∏ i ∈ s, v i) ≫ u = ∏ i ∈ s, (v i ≫ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.one_comp]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.mul_comp, ih]

/-- Conjugating a splitting `Σ_i ψ_i φ_i = 1` by an isomorphism of commutative monoid objects. -/
private theorem finsetProd_conj_eq_id {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y : C} [MonObj X] [IsCommMonObj X] [MonObj Y] [IsCommMonObj Y]
    {I : Type*} [Fintype I] {Z : I → C} (θ : X ≅ Y) [IsMonHom θ.hom] (φ : ∀ i, Y ⟶ Z i)
    (ψ : ∀ i, Z i ⟶ Y) (h : ∏ i, (φ i ≫ ψ i) = 𝟙 Y) :
    ∏ i, ((θ.hom ≫ φ i) ≫ ψ i ≫ θ.inv) = 𝟙 X := by
  calc ∏ i, ((θ.hom ≫ φ i) ≫ ψ i ≫ θ.inv) = θ.hom ≫ (∏ i, (φ i ≫ ψ i)) ≫ θ.inv := by
        rw [finsetProd_comp_monObj, comp_finsetProd_monObj]
        exact Finset.prod_congr rfl fun i _ => by simp only [Category.assoc]
    _ = 𝟙 X := by rw [h, Category.id_comp, Iso.hom_inv_id]

/-- Conjugating `Ν φ = φ^m` and `ψ Ν = ψ^m` by an isomorphism of monoid objects. -/
private theorem conj_pow_of_comm {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y M N : C} [MonObj X] [MonObj Y] [MonObj M] (θ : X ≅ Y) [IsMonHom θ.hom] {F : X ⟶ X}
    {FT : Y ⟶ Y} (hc : F ≫ θ.hom = θ.hom ≫ FT) (φ : Y ⟶ M) (ψ : N ⟶ Y) (m : ℕ)
    (h1 : FT ≫ φ = φ ^ m) (h2 : ψ ≫ FT = ψ ^ m) :
    F ≫ θ.hom ≫ φ = (θ.hom ≫ φ) ^ m ∧ (ψ ≫ θ.inv) ≫ F = (ψ ≫ θ.inv) ^ m := by
  have hc' : θ.inv ≫ F = FT ≫ θ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  constructor
  · rw [← Category.assoc, hc, Category.assoc, h1, MonObj.comp_pow]
  · rw [Category.assoc, hc', ← Category.assoc, h2, MonObj.pow_comp]

set_option maxHeartbeats 400000 in
include hFK hηK hF hgen hηΩ hηΩη hFE hinj hκ hgenus hg hdef hj hηC in
/-- S1 of Lemma 4.1, strong form: step (a)+(d) of #1977 (`splitlocal.tex` l.146–151). Let `k ⊆ ℂ_p`
be finite over `ℚ_p`, `K₀ ⊆ E ⊆ ℂ_p` with `E` finite over `k`, and `D` a curve over `K₀` with
function field `F_{K₀}` and function field `F` over `ℂ_p`, through compatible generic points
`η_{K₀}` and `η_Ω`. Let `F_E ⊆ F` be the function field of `D_E`, generated by `F_{K₀}` and `E`. Let
`w_1, …, w_r` be distinct valuation subrings of `F` over `𝒪_{ℂ_p}`, each defined over `E`
(`IsDefinedOver`), whose residue fields are function fields over `κ = 𝒪_{ℂ_p}/𝔪 = 𝔽̄_p`, with
`Σ g(κ(w_i)) = g(F) ≥ 2`. Fix an embedding `j : κ̄_E → κ` over the residue field of `O_E`. For each
`i` let `C_i` be a curve over `κ̄_E` whose function field is `κ(w_i)` (through `j`), with Jacobian
`J(C_i)`.

Then the Jacobian `J` of `D`, base changed to `E`, has a good model `𝒜` over `O_E`. Its
geometric special fibre `𝒜₀` carries homomorphisms `φ_i : 𝒜₀ → J(C_i)` and
`ψ_i : J(C_i) → 𝒜₀` with `Σ_i ψ_i φ_i = 1`.

Let `(τ_s)_{s ∈ M}` be automorphisms of `D_{ℂ_p}`, acting on `F` by `τ_{s,F}`, each of which
fixes `w_i` and acts trivially on `κ(w_i)`. Let `ν` be an endomorphism of `J` over `K₀` with
`ν_{ℂ_p} = Σ_s τ_{s,*}`, and `Ν` its extension to `𝒜`. Then `Ν₀` acts on the `i`-th factor as
multiplication by `|M|`, on both sides: `φ_i Ν₀ = |M| φ_i` and `Ν₀ ψ_i = |M| ψ_i` (written
multiplicatively, as powers in the monoid of morphisms to a group object). For one automorphism
this says that `τ` acts trivially on the `i`-th factor; the sums are the norms of #1977.

Proof. Let `T = E^{ur} ⊆ ℂ_p`, with `ρ : O_T → κ̄_E` over the special point
(`exists_strictHenselian_unramified`). Over `O_T` the statement holds with the fibre `𝒜_{T,ρ}` of
a good model `𝒜_T` (`exists_goodModel_specialFibre_splitting_of_strictHenselian`, the main step).
`𝒜_T` descends to a good model `𝒜` over `O_E` with `θ : 𝒜₀ ≅ 𝒜_{T,ρ}`, compatibly with extensions
of endomorphisms (`exists_goodModel_specialFibreIso_of_unramified`). Then `φ_i = φ_{T,i} θ` and
`ψ_i = θ⁻¹ ψ_{T,i}`. The goal divides here because over `O_T` the normal model of `D_T` has a
section, which the relative Picard scheme needs, and its components are geometrically integral.

Genus-`0` valuations contribute zero factors. -/
theorem exists_goodModel_specialFibre_splitting :
    ∃ (𝒜 : (ofTC (𝒥.J.baseChange E)).GoodModel (intSubring p E))
      (φ : ∀ i, 𝒜.specialFibre ⟶ (ofTC (𝒥C i).J).sch)
      (ψ : ∀ i, (ofTC (𝒥C i).J).sch ⟶ 𝒜.specialFibre),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ ∏ i, (φ i ≫ ψ i) = 𝟙 _ ∧
      ∀ (M : Type) (τ : M → Aut (D.baseChange ℂ_[p])) (τF : M → F ≃ₐ[ℂ_[p]] F),
        (∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ) →
        ∀ i, (∀ s, (w i).comap (τF s : F →+* F) = w i) →
          (∀ s, ∀ x ∈ w i, (w i).valuation (τF s x - x) < 1) →
          ∀ (y₀ : D.Point ℂ_[p]) (ν : AbelianVariety.End 𝒥.J),
            AbelianVariety.End.baseChange 𝒥.J ℂ_[p] ν = ∑ᶠ s, 𝒥.autAction ℂ_[p] y₀ (τ s) →
            ∀ Ν : 𝒜.sch ⟶ 𝒜.sch,
              𝒜.IsExtension 𝒜
                (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
              (Over.pullback (specialPoint (intSubring p E))).map Ν ≫ φ i =
                  φ i ^ Nat.card M ∧
                ψ i ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν =
                  ψ i ^ Nat.card M := by
  obtain ⟨T, _, _, _, _, _, hsc, hun, hT, hsep, ρ, hρ, hjρ⟩ :=
    exists_strictHenselian_unramified E j hj
  obtain ⟨𝒜T, φT, ψT, hφT, hψT, hprodT, hNT⟩ :=
    exists_goodModel_specialFibre_splitting_of_strictHenselian E 𝒥 hFK ηK hηK hF hgen ηΩ hηΩ hηΩη
      hFE w hinj hw hκ hgenus hg hdef j C 𝒥C ηC hηC T hsc hun ρ hjρ
  have := CpExt.isDiscreteValuationRing_intSubring_of_finiteDimensional p E
  have := CpExt.henselianLocalRing_intSubring p E inferInstance
  obtain ⟨𝒜, θ, hθ, hc⟩ := exists_goodModel_specialFibreIso_of_unramified hT hun hsep 𝒜T ρ hρ
  refine ⟨𝒜, fun i => θ.hom ≫ φT i, fun i => ψT i ≫ θ.inv, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have := hφT i
    infer_instance
  · have := hψT i
    infer_instance
  · exact finsetProd_conj_eq_id θ φT ψT hprodT
  · intro M τ τF hτ i hfix htriv y₀ ν hν Ν hΝ
    have hex := (𝒜T.existsUnique_isExtension 𝒜T (AbelianVariety.Hom.baseChange
      (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) T)).exists
    obtain ⟨h1, h2⟩ := hNT M τ τF hτ i hfix htriv y₀ ν hν _ hex.choose_spec
    have hcN := hc _ Ν _ hΝ hex.choose_spec
    exact conj_pow_of_comm θ hcN (φT i) (ψT i) _ h1 h2

end CompactType

end SectionConjecture.Standard
