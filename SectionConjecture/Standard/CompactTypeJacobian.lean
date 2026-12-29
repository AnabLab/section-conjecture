import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.GoodModelUnramifiedDescent
import SectionConjecture.Standard.FunctionFieldStrictHenselian
import SectionConjecture.Standard.CompactTypeModel
import SectionConjecture.Standard.StrictHenselianUnramified
import SectionConjecture.Standard.ValuationsFunctionField
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.Foundations.DeckAction
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import SectionConjecture.Standard.CompactTypeJacobianProofs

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

/-- (Transport for #2313.) **A splitting of the special fibre transports along an isomorphism of
residue fields.** Let `R` be a local ring, `σ : κ(R) ≃ κ'` an isomorphism of fields, `G` a
commutative group object over `R`, and `A_i` abelian varieties over `κ'`. Homomorphisms
`φ'_i : G_{κ(R)} → (A_i)_{κ(R)}` and `ψ'_i` with `Σ_i ψ'_i φ'_i = 1` give homomorphisms
`φ_i : G_ρ → A_i` and `ψ_i` with `Σ_i ψ_i φ_i = 1`, where `ρ = σ ∘ residue`; and every relation
`Ν φ'_i = n φ'_i` or `ψ'_i Ν = n ψ'_i` for an endomorphism `Ν` of `G` carries over.

`Spec σ` is an isomorphism of schemes. Pullback along it is an equivalence of the categories over
`Spec κ(R)` and over `Spec κ'` that preserves finite products, hence monoid objects and their
morphisms. It maps `G_{κ(R)}` to `G_ρ` (`Over.pullbackComp`) and `(A_i)_{κ(R)}` to `A_i`. -/
theorem transport_splitting_residue {R : Type} [CommRing R] [IsLocalRing R] {κ' : Type}
    [Field κ'] (σ : ResidueField R ≃+* κ') (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
    {V : Type} [Fintype V] (A : V → AbelianVariety κ') :
    letI : Algebra κ' (ResidueField R) := σ.symm.toRingHom.toAlgebra
    ∀ (φ' : ∀ i, (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).obj G ⟶
        (ofTC ((A i).baseChange (ResidueField R))).sch)
      (ψ' : ∀ i, (ofTC ((A i).baseChange (ResidueField R))).sch ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).obj G),
      (∀ i, IsMonHom (φ' i)) → (∀ i, IsMonHom (ψ' i)) → ∏ i, (φ' i ≫ ψ' i) = 𝟙 _ →
      ∃ (φ : ∀ i, (Over.pullback (Spec.map
          (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).obj G ⟶ (ofTC (A i)).sch)
        (ψ : ∀ i, (ofTC (A i)).sch ⟶ (Over.pullback (Spec.map
          (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).obj G),
        (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ ∏ i, (φ i ≫ ψ i) = 𝟙 _ ∧
        ∀ (Ν : G ⟶ G) [IsMonHom Ν] (i : V) (n : ℕ),
          ((Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).map Ν ≫ φ' i =
              φ' i ^ n →
            (Over.pullback (Spec.map (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).map Ν ≫
              φ i = φ i ^ n) ∧
          (ψ' i ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).map Ν =
              ψ' i ^ n →
            ψ i ≫ (Over.pullback (Spec.map
              (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).map Ν = ψ i ^ n) := by
  intro φ' ψ' hφ' hψ' hprod
  letI : Algebra κ' (ResidueField R) := σ.symm.toRingHom.toAlgebra
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let r := Spec.map (CommRingCat.ofHom (residue R))
  let t := Spec.map (CommRingCat.ofHom (algebraMap κ' (ResidueField R)))
  have hc : Spec.map (CommRingCat.ofHom (σ.toRingHom.comp (residue R))) = s ≫ r := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hid : 𝟙 (Spec (.of κ')) = s ≫ t := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact (σ.apply_symm_apply x).symm
  let F := Over.pullback s
  -- `G_ρ ≅ (G_{κ(R)})_{κ'}`
  haveI : IsMonHom (Iso.refl ((Over.pullback r).obj G)).hom :=
    inferInstanceAs (IsMonHom (𝟙 _))
  let θG := SAVGoodModel.pullbackCompIso hc G (Iso.refl ((Over.pullback r).obj G))
  haveI : IsMonHom θG.hom := SAVGoodModel.isMonHom_pullbackCompIso hc G _
  have hcN : ∀ Ν : G ⟶ G, (Over.pullback (Spec.map
      (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).map Ν ≫ θG.hom =
        θG.hom ≫ F.map ((Over.pullback r).map Ν) := fun Ν ↦
    SAVGoodModel.pullbackCompIso_naturality hc _ _ Ν _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  -- `((A_i)_{κ(R)})_{κ'} ≅ A_i`, as group objects
  let θM : ∀ i, F.mapMon.obj ((Over.pullback t).mapMon.obj (Mon.mk (ofTC (A i)).sch)) ≅
      Mon.mk (ofTC (A i)).sch := fun i ↦
    Functor.mapMonCompIso.symm.app _ ≪≫
      (Functor.mapMonNatIso (Over.pullbackComp s t)).symm.app _ ≪≫
      SAVGoodModel.monPullbackCongr hid.symm _ ≪≫
      (Functor.mapMonNatIso Over.pullbackId).app _ ≪≫ Functor.mapMonIdIso.app _
  let θA : ∀ i, F.obj (ofTC ((A i).baseChange (ResidueField R))).sch ≅ (ofTC (A i)).sch :=
    fun i ↦ (Mon.forget _).mapIso (θM i)
  haveI : ∀ i, IsMonHom (θA i).hom := fun i ↦ (θM i).hom.isMonHom_hom
  haveI : ∀ i, IsMonHom (θA i).inv := fun i ↦ (θM i).inv.isMonHom_hom
  have hpow : ∀ {X Y : Over (Spec (.of (ResidueField R)))} [MonObj Y] (f : X ⟶ Y) (n : ℕ),
      F.map (f ^ n) = F.map f ^ n := fun f n ↦ map_pow F.homMonoidHom f n
  haveI := hφ'
  haveI := hψ'
  refine ⟨fun i ↦ θG.hom ≫ F.map (φ' i) ≫ (θA i).hom,
    fun i ↦ ((θA i).inv ≫ F.map (ψ' i)) ≫ θG.inv, fun i ↦ inferInstance, fun i ↦ inferInstance,
    ?_, fun Ν _ i n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · refine SectionConjecture.Standard.finsetProd_conj_eq_id θG _ _ ?_
    have e : ∀ i, (F.map (φ' i) ≫ (θA i).hom) ≫ (θA i).inv ≫ F.map (ψ' i) =
        F.homMonoidHom (φ' i ≫ ψ' i) := fun i ↦ by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.homMonoidHom_apply,
        Functor.map_comp]
    simp only [e]
    rw [← map_prod, hprod, Functor.homMonoidHom_apply, Functor.map_id]
  · rw [reassoc_of% (hcN Ν), ← Functor.map_comp_assoc, h, hpow, MonObj.pow_comp,
      MonObj.comp_pow]
  · have hc' : θG.inv ≫ (Over.pullback (Spec.map
        (CommRingCat.ofHom (σ.toRingHom.comp (residue R))))).map Ν =
          F.map ((Over.pullback r).map Ν) ≫ θG.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hcN, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have h' : ((θA i).inv ≫ F.map (ψ' i)) ≫ F.map ((Over.pullback r).map Ν) =
        ((θA i).inv ≫ F.map (ψ' i)) ^ n := by
      rw [Category.assoc, ← Functor.map_comp, h, hpow, MonObj.comp_pow]
    rw [Category.assoc ((θA i).inv ≫ F.map (ψ' i)), hc',
      ← Category.assoc ((θA i).inv ≫ F.map (ψ' i)), h', MonObj.pow_comp]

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

include hsc hjρ in
/-- (Transport for #2313.) **`ρ` identifies the residue field of `O_T` with `κ̄_E`.** There is a
ring isomorphism `σ : κ(O_T) ≃ κ̄_E` with `σ ∘ residue = ρ`.

`ρ` vanishes exactly on the maximal ideal, as `j ∘ ρ` is the residue map of `O_T` and `j` is
injective, so `ρ` induces an embedding `σ : κ(O_T) → κ̄_E`. `κ(O_T)` is separably closed (`hsc`)
and algebraic over `𝔽_p`, as it embeds in the residue field of `𝒪_{ℂ_p}`, so it is perfect, hence
algebraically closed. `κ̄_E` is algebraic over `𝔽_p ⊆ σ(κ(O_T))`, so `σ` is onto. -/
theorem exists_residueField_ringEquiv :
    ∃ σ : ResidueField (intSubring p T) ≃+* AlgebraicClosure (ResidueField (intSubring p E)),
      σ.toRingHom.comp (residue (intSubring p T)) = ρ := by
  -- `κ(O_T) → κ` is onto, as `κ` is separable over `κ(O_T)`, which is separably closed
  have := FundamentalInequality.isLocalHom_toMap (comap_padicComplexInt_intSubring T)
  let e : ResidueField (intSubring p T) →+* ResidueField (PadicComplexInt p) :=
    ResidueField.map (FundamentalInequality.toMap (comap_padicComplexInt_intSubring T))
  let _ : Algebra (ResidueField (intSubring p T)) (ResidueField (PadicComplexInt p)) :=
    e.toAlgebra
  have := isSeparable_residueField_padicComplexInt p (κ := ResidueField (intSubring p T))
  have : IsSepClosed (ResidueField (intSubring p T)) := hsc
  have he : Function.Bijective e := ⟨e.injective, IsSepClosed.algebraMap_surjective
    (k := ResidueField (intSubring p T)) (K := ResidueField (PadicComplexInt p))⟩
  -- `j` is an isomorphism, as `κ` is algebraic over every subfield
  let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
    (ResidueField (PadicComplexInt p)) := j.toAlgebra
  have := isSeparable_residueField_padicComplexInt p
    (κ := AlgebraicClosure (ResidueField (intSubring p E)))
  have hjb : Function.Bijective j := IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(RingEquiv.ofBijective e he).trans (RingEquiv.ofBijective j hjb).symm,
    RingHom.ext fun x ↦ hjb.1 ?_⟩
  refine ((RingEquiv.ofBijective j hjb).apply_symm_apply _).trans ?_
  exact (RingHom.congr_fun hjρ x).symm

include hFK hηK hF hgen hηΩ hηΩη hFE in
/-- (Step 1 of #2313, the function field.) **The function field of `D_T`.** There is a function
field `F_T ⊆ F` of `D_T = (D_E)_T` over `T`, generated by `F_E` and `T`, with a generic point
`η_T`, compatible with `η_Ω` through `(D_T)_{ℂ_p} ≅ D_{ℂ_p}`, of the same genus as `F`.

`F_T` is the fraction field of `T ⊗_{K₀} F_{K₀}` (`ConstantExtension`, as in
`Standard.CurveAutDescent.tensorGenericPoint`), and it embeds in `F` as `F` is the fraction field
of `ℂ_p ⊗_{K₀} F_{K₀}` (`hgen`). The genus does not change under the separable constant field
extension `ℂ_p / T` (`TauCeti.genus`, `CurveFunctionFieldBaseChange`). The proof is in
`FunctionFieldStrictHenselian.lean`. -/
theorem exists_functionField_strictHenselian :
    ∃ (FT : Type) (_ : Field FT) (_ : Algebra T FT) (_ : Algebra FT F) (_ : IsScalarTower T FT F)
      (ηT : SAV.spec T FT ⟶ ((D.baseChangeCurve E).baseChangeCurve T).toOver),
      IsCurveFunctionField T FT ∧ (Flat ηT.left ∧ Mono ηT.left) ∧
      TauCeti.genus T FT = TauCeti.genus ℂ_[p] F ∧
      Set.range (algebraMap FT F) =
        (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap T F)) : Set F) ∧
      IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FT F)) = ⊤ ∧
      (ηΩ ≫ (SmoothProjCurve.curveTowerIso E ℂ_[p] D).inv ≫
          (SmoothProjCurve.curveTowerIso T ℂ_[p] (D.baseChangeCurve E)).inv).left ≫
            pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap FT F)) ≫ ηT.left := by
  let _ : Algebra K₀ T := ((algebraMap E T).comp (algebraMap K₀ E)).toAlgebra
  have _ : IsScalarTower K₀ E T := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₀ T ℂ_[p] := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ E T, ← IsScalarTower.algebraMap_apply E T ℂ_[p],
      ← IsScalarTower.algebraMap_apply]
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] ℂ_[p]).injective
  have := (algebraMap K₀ ℂ_[p]).charZero
  have := (algebraMap T ℂ_[p]).charZero
  exact FunctionFieldStrictHenselian.exists_functionField hFK ηK hηK hF hgen ηΩ hηΩη hFE

include hF hw hκ hgenus hinj hdef hsc hun in
/-- (Step 1 of #2313, the valuations.) **The restrictions `v_i = w_i ∩ F_T`.** For the function
field `F_T ⊆ F` generated by `F_E` and `T`, the valuations `v_i = w_i ∩ F_T` lie over `O_T`, are
distinct, have ramification index `1` over `O_T`, and their residue fields are function fields over
`κ(O_T)` of the same genus as `κ(w_i)` over `κ = 𝒪_{ℂ_p}/𝔪`.

`e = 1`: every value of `w_i` on `F_E^×` is a value on `E^×` (`IsDefinedOver`), and every value on
`T^×` is one on `E^×` (`hun`); `F_T` is generated by `F_E` and `T`, and `w_i` restricted to `F_T` is
the Gauss extension. `κ(w_i)` is generated over `κ` by the residues of `F_E` (`IsDefinedOver`), and
`κ(O_T) → κ` is an isomorphism (`hsc`, both are algebraic closures of `𝔽_p`), so
`κ(v_i) → κ(w_i)` is an isomorphism compatible with the constants.

Injectivity uses that `F_T` generates `F` over `ℂ_p` (`hgenT`). If `v_i = v_j`, then `w_i` and
`w_j` agree on the compositum `T̂ F_T` of `F_T` with the completion `T̂ ⊆ ℂ_p` of `T`, since
`F_T` is dense in it for both. `T̂` is complete and discretely valued with residue field `κ`, so
every finite-dimensional `T̂`-subspace of `T̂ F_T` has an orthogonal basis; by `e = 1` and
`κ(v_i) ≅ κ(w_i)` it can be taken of value `0` with residues linearly independent over `κ`. Then
`w_i (Σ c_k g_k) = min_k v(c_k)` for `c_k ∈ ℂ_p`, so `w_i` is determined by its restriction on
`ℂ_p[F_T]`, whose fraction field is `F` (`hgenT`). Hence `w_i = w_j`, and `i = j` (`hinj`).
Without `hgenT` this fails: for `F = ℂ_3(x)`, `F_T = T(t)` with `t = x(x - 1)/3`, the Gauss
valuations in `x/3` and in `(x - 1)/3` have the same restriction to `F_T`.
The proof (`ValuationsFunctionField.lean`) replaces `T̂` by the maximal unramified extensions of
the finite extensions of `ℚ_p`, whose union is dense in `ℂ_p`. -/
theorem valuations_functionField {FT : Type} [Field FT] [Algebra T FT] [Algebra FT F]
    [IsScalarTower T FT F] (hFTc : IsCurveFunctionField T FT)
    (hFT : Set.range (algebraMap FT F) =
      (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap T F)) : Set F))
    (hgenT : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FT F)) = ⊤) :
    ∃ hv : ∀ i, ((w i).comap (algebraMap FT F)).comap (algebraMap T FT) = intSubring p T,
      Function.Injective (fun i => (w i).comap (algebraMap FT F)) ∧
      (∀ i, ∀ x : FT, x ≠ 0 → ∃ c : T, ((w i).comap (algebraMap FT F)).valuation x =
        ((w i).comap (algebraMap FT F)).valuation (algebraMap T FT c)) ∧
      (∀ i, letI := FundamentalInequality.residueAlgebra (hv i)
        TauCeti.IsFunctionField (ResidueField (intSubring p T))
          (ResidueField ((w i).comap (algebraMap FT F)))) ∧
      ∀ i, (letI := FundamentalInequality.residueAlgebra (hv i)
        TauCeti.genus (ResidueField (intSubring p T))
          (ResidueField ((w i).comap (algebraMap FT F)))) =
        (letI := residueAlgebra (hw i)
        TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))) := by
  -- the residues of `F_E` are residues of `F_T`
  have hres (i : I) (y) (hy : y ∈ {y : ResidueField (w i) | ∃ x : FE,
      ∃ hx : algebraMap FE F x ∈ w i, residue (w i) ⟨algebraMap FE F x, hx⟩ = y}) :
      ∃ x : FT, ∃ hx : algebraMap FT F x ∈ w i, residue (w i) ⟨_, hx⟩ = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨z, hz⟩ : algebraMap FE F x ∈ Set.range (algebraMap FT F) := by
      rw [hFT]
      exact Subfield.subset_closure (.inl ⟨x, rfl⟩)
    exact ⟨z, hz ▸ hx, congrArg (residue (w i)) (Subtype.ext hz)⟩
  refine ⟨fun i ↦ ValuationsFunctionField.comap_comap_eq T (hw i), fun i j hij ↦ hinj ?_,
    fun i x hx ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ValuationsFunctionField.eq_of_comap_eq T hF.trdeg_eq_one hFT (hw i) (hκ i) (hdef i).1
      hsc hun hgenT (hw j) (hκ j) hij
  · exact ValuationsFunctionField.exists_valuation_comap_eq T hF.trdeg_eq_one hFT (hw i) (hκ i)
      (hdef i).1 hx
  · exact (ValuationsFunctionField.isFunctionField_and_genus_eq T (hw i) hsc (hres i) (hdef i).2
      (hκ i) _).1
  · exact (ValuationsFunctionField.isFunctionField_and_genus_eq T (hw i) hsc (hres i) (hdef i).2
      (hκ i) _).2

include hw hdef hηC hsc hjρ in
/-- (Transport for #2313.) **The residue curves over `κ(O_T)`.** Let `σ : κ(O_T) ≃ κ̄_E` with
`σ ∘ residue = ρ`. The base change of `C_i` along `σ⁻¹` has function field `κ(v_i)`, for
`v_i = w_i ∩ F_T`: there is a generic point `Spec κ(v_i) → (C_i)_{κ(O_T)}`.

The function field of `(C_i)_{κ(O_T)}` is `κ(w_i)`, with `κ(O_T)` acting through `j ∘ σ`, which is
the residue map of `O_T` by `hjρ`. `κ(v_i) → κ(w_i)` is an isomorphism compatible with these
constants (`IsDefinedOver` and `hsc`, as in `valuations_functionField`). -/
theorem exists_genericPoint_residueCurve
    (σ : ResidueField (intSubring p T) ≃+* AlgebraicClosure (ResidueField (intSubring p E)))
    (hσ : σ.toRingHom.comp (residue (intSubring p T)) = ρ) {FT : Type} [Field FT]
    [Algebra T FT] [Algebra FT F] [IsScalarTower T FT F]
    (hFT : Set.range (algebraMap FT F) =
      (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap T F)) : Set F))
    (i : I) (hv : ((w i).comap (algebraMap FT F)).comap (algebraMap T FT) = intSubring p T) :
    let : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (intSubring p T)) := σ.symm.toRingHom.toAlgebra
    letI := FundamentalInequality.residueAlgebra hv
    ∃ ηC' : SAV.spec (ResidueField (intSubring p T))
        (ResidueField ((w i).comap (algebraMap FT F))) ⟶
          ((C i).baseChangeCurve (ResidueField (intSubring p T))).toOver,
      Flat ηC'.left ∧ Mono ηC'.left := by
  intro _
  let _ := residueAlgebra (hw i)
  let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) :=
    ((algebraMap (ResidueField (PadicComplexInt p)) (ResidueField (w i))).comp j).toAlgebra
  -- the residue map `r : κ(v_i) → κ(w_i)`
  have := FundamentalInequality.isLocalHom_toMap (w := w i)
    (V := (w i).comap (algebraMap FT F)) rfl
  let r : ResidueField ((w i).comap (algebraMap FT F)) →+* ResidueField (w i) :=
    ResidueField.map (FundamentalInequality.toMap (w := w i)
      (V := (w i).comap (algebraMap FT F)) rfl)
  have key : ∀ t : intSubring p T,
      r (algebraMap (ResidueField (intSubring p T)) _ (residue _ t)) =
        algebraMap (ResidueField (PadicComplexInt p)) (ResidueField (w i))
          (j (σ (residue _ t))) := fun t ↦ by
    have h := RingHom.congr_fun hjρ t
    rw [RingHom.comp_apply] at h
    rw [show σ (residue _ t) = ρ t from RingHom.congr_fun hσ t, h]
    exact congrArg (residue (w i)) (Subtype.ext (IsScalarTower.algebraMap_apply T FT F t).symm)
  -- `r` is onto: its image contains `κ` and the residues of `F_E`, which generate `κ(w_i)`
  have := isSeparable_residueField_padicComplexInt p
    (κ := AlgebraicClosure (ResidueField (intSubring p E)))
  have hjb : Function.Bijective j := by
    let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (PadicComplexInt p)) := j.toAlgebra
    have := isSeparable_residueField_padicComplexInt p
      (κ := AlgebraicClosure (ResidueField (intSubring p E)))
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hsurj : Function.Surjective r := by
    let K : IntermediateField (ResidueField (PadicComplexInt p)) (ResidueField (w i)) :=
      r.fieldRange.toIntermediateField fun c ↦ by
        obtain ⟨a, rfl⟩ := hjb.2 c
        obtain ⟨y, rfl⟩ := σ.surjective a
        obtain ⟨t, rfl⟩ := residue_surjective y
        exact RingHom.mem_fieldRange.mpr ⟨_, key t⟩
    have hS : {y : ResidueField (w i) | ∃ x : FE, ∃ hx : algebraMap FE F x ∈ w i,
        residue (w i) ⟨algebraMap FE F x, hx⟩ = y} ⊆ K := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ : algebraMap FE F x ∈ Set.range (algebraMap FT F) := by
        rw [hFT]
        exact Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
      have hyv : y ∈ (w i).comap (algebraMap FT F) := by
        rw [ValuationSubring.mem_comap, hy]
        exact hx
      exact RingHom.mem_fieldRange.mpr ⟨residue _ ⟨y, hyv⟩,
        congrArg (residue (w i)) (Subtype.ext hy)⟩
    intro z
    have hz : z ∈ K := IntermediateField.adjoin_le_iff.mpr hS (by
      rw [(hdef i).2]
      exact IntermediateField.mem_top)
    exact RingHom.mem_fieldRange.mp hz
  let rE := RingEquiv.ofBijective r ⟨r.injective, hsurj⟩
  -- `r⁻¹` intertwines the constants `κ̄_E → κ(w_i)` and `κ̄_E → κ(O_T) → κ(v_i)`
  have hcomp : (rE.symm : ResidueField (w i) →+* _).comp
      (algebraMap (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i))) =
        (algebraMap (ResidueField (intSubring p T)) _).comp
          (algebraMap (AlgebraicClosure (ResidueField (intSubring p E))) _) := by
    ext a
    obtain ⟨y, rfl⟩ := σ.surjective a
    obtain ⟨t, rfl⟩ := residue_surjective y
    apply rE.injective
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact (key t).symm.trans (congrArg r (congrArg (algebraMap (ResidueField (intSubring p T))
      (ResidueField ((w i).comap (algebraMap FT F)))) (σ.symm_apply_apply (residue _ t)).symm))
  have hη := Over.w (ηC i)
  let f : Spec (.of (ResidueField ((w i).comap (algebraMap FT F)))) ⟶
      ((C i).baseChangeCurve (ResidueField (intSubring p T))).toOver.left :=
    pullback.lift (Spec.map (CommRingCat.ofHom (rE.symm : ResidueField (w i) →+* _)) ≫
      (ηC i).left) (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField (intSubring p T))
        (ResidueField ((w i).comap (algebraMap FT F)))))) (by
      rw [Category.assoc, hη]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      exact RingHom.congr_fun hcomp x)
  refine ⟨Over.homMk f (pullback.lift_snd _ _ _), ?_⟩
  -- `f` is `Spec κ(v_i) ≅ Spec κ(w_i) → C_i`, read on `(C_i)_{κ(O_T)} ≅ C_i`
  have : IsIso (CommRingCat.ofHom (algebraMap (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (intSubring p T)))) := σ.symm.toCommRingCatIso.isIso_hom
  have : IsIso (CommRingCat.ofHom (rE.symm : ResidueField (w i) →+* _)) :=
    rE.symm.toCommRingCatIso.isIso_hom
  have hf : f = (Spec.map (CommRingCat.ofHom (rE.symm : ResidueField (w i) →+* _)) ≫
      (ηC i).left) ≫ inv (pullback.fst _ _) := by
    rw [IsIso.eq_comp_inv]
    exact pullback.lift_fst _ _ _
  have := (hηC i).1
  have := (hηC i).2
  change Flat f ∧ Mono f
  rw [hf]
  exact ⟨inferInstance, inferInstance⟩

include hw hηC hsc hjρ in
/-- (Transport for #2313.) **The Jacobian of a residue curve of genus `0` is trivial**, so it
splits off any commutative group scheme `Y` over `κ̄_E` with zero maps: if `κ(w_i)` has genus `0`,
there are homomorphisms `φ : Y → J(C_i)` and `ψ : J(C_i) → Y` with `ψ φ = 1` (the unit), on which
every endomorphism of `Y` acts as any power.

`C_i` has genus `0` (`κ̄_E ≅ κ` through `j`, by `hsc` and `hjρ`), so `J(C_i)` has dimension `0`
(`JacobianGenus`) and is the trivial group scheme: every morphism into it is the same. -/
theorem exists_trivial_splitting_of_genus_eq_zero (i : I)
    (h0 : (letI := residueAlgebra (hw i)
      TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))) = 0)
    (Y : Over (Spec (.of (AlgebraicClosure (ResidueField (intSubring p E))))))
    [GrpObj Y] [IsCommMonObj Y] :
    ∃ (φ0 : Y ⟶ (ofTC (𝒥C i).J).sch) (ψ0 : (ofTC (𝒥C i).J).sch ⟶ Y),
      IsMonHom φ0 ∧ IsMonHom ψ0 ∧ φ0 ≫ ψ0 = 1 ∧
        ∀ (Ν : Y ⟶ Y) [IsMonHom Ν] (n : ℕ), Ν ≫ φ0 = φ0 ^ n ∧ ψ0 ≫ Ν = ψ0 ^ n := by
  let _ := residueAlgebra (hw i)
  let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) :=
    ((algebraMap (ResidueField (PadicComplexInt p)) (ResidueField (w i))).comp j).toAlgebra
  let _ : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
    (ResidueField (PadicComplexInt p)) := j.toAlgebra
  have : IsScalarTower (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (PadicComplexInt p)) (ResidueField (w i)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := isSeparable_residueField_padicComplexInt p
    (κ := AlgebraicClosure (ResidueField (intSubring p E)))
  -- `κ(w_i)` is the function field of `C_i`, of genus `0` over `κ̄_E` as over `κ`
  have hF := (C i).isFunctionField_of_flat_mono (ηC i) (hηC i)
  have hE := KummerGenus.isCurveFunctionField hF
  have hex : IsIntegrallyClosedIn (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (w i)) :=
    TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr hE.algClosed
  have htop : TauCeti.constantCompositum (ResidueField (w i)) (ResidueField (PadicComplexInt p))
      (ResidueField (w i)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ IntermediateField.algebraMap_mem _ x
  have hg := TauCeti.genus_eq_genus_of_constantCompositum_eq_top
    (k := AlgebraicClosure (ResidueField (intSubring p E))) (k' := ResidueField (PadicComplexInt p))
    (F := ResidueField (w i)) (F' := ResidueField (w i)) hF hex htop
  -- so `J(C_i)` has dimension `0`, and all morphisms into it agree
  have hd := dimNat_eq_zero_of_genus_eq_zero hE (C i) (𝒥C i) (ηC i) (hηC i) (hg.symm.trans h0)
  have : IsIso (ofTC (𝒥C i).J).sch.hom := isIso_sch_hom_of_dimNat_eq_zero _ hd
  have hext : ∀ {Z : Over (Spec (.of (AlgebraicClosure (ResidueField (intSubring p E)))))}
      (f g : Z ⟶ (ofTC (𝒥C i).J).sch), f = g := fun f g ↦ by
    ext1
    rw [← cancel_mono (ofTC (𝒥C i).J).sch.hom, Over.w f, Over.w g]
  refine ⟨1, 1, ⟨hext _ _, hext _ _⟩, ?_, MonObj.comp_one _, fun Ν _ n ↦ ⟨hext _ _, ?_⟩⟩
  · exact (inferInstance : IsMonHom (toUnit _ ≫ η[Y]))
  · rw [MonObj.one_comp, one_pow]

/-- (Transport for #2313.) **The action hypotheses over `D_T`.** Automorphisms `τ_s` of `D_{ℂ_p}`
compatible with `η_Ω` give automorphisms `τ'_s` of `(D_T)_{ℂ_p}`, conjugate through
`(D_T)_{ℂ_p} ≅ D_{ℂ_p}` (`SmoothProjCurve.curveTowerIso`) and compatible with the transported
generic point. If `ν_{ℂ_p} = Σ_s τ_{s,*}`, then also `(ν_T)_{ℂ_p} = Σ_s τ'_{s,*}` for the Jacobian
`J_T = (J_E)_T` of the Abel–Jacobi system `(𝒥_E)_T`, at the point `y'_0` over `y₀`.

The second part follows from `AbelJacobiSystem.autAction_baseChange_avTowerIso`, applied to the two
steps `K₀ ⊆ E ⊆ T`, and the compatibility of base change of homomorphisms with
`avTowerIso`. -/
theorem exists_aut_strictHenselian (M : Type) (τ : M → Aut (D.baseChange ℂ_[p]))
    (τF : M → F ≃ₐ[ℂ_[p]] F) (hτ : ∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ)
    (y₀ : D.Point ℂ_[p]) (ν : AbelianVariety.End 𝒥.J)
    (hν : AbelianVariety.End.baseChange 𝒥.J ℂ_[p] ν = ∑ᶠ s, 𝒥.autAction ℂ_[p] y₀ (τ s)) :
    ∃ (τ' : M → Aut (((D.baseChangeCurve E).baseChangeCurve T).baseChange ℂ_[p]))
      (y₀' : ((D.baseChangeCurve E).baseChangeCurve T).Point ℂ_[p]),
      (∀ s, (ηΩ ≫ (SmoothProjCurve.curveTowerIso E ℂ_[p] D).inv ≫
          (SmoothProjCurve.curveTowerIso T ℂ_[p] (D.baseChangeCurve E)).inv) ≫ (τ' s).hom =
        SAV.specMap (τF s).toAlgHom ≫ ηΩ ≫ (SmoothProjCurve.curveTowerIso E ℂ_[p] D).inv ≫
          (SmoothProjCurve.curveTowerIso T ℂ_[p] (D.baseChangeCurve E)).inv) ∧
      AbelianVariety.End.baseChange ((𝒥.baseChange E).baseChange T).J ℂ_[p]
          (AbelianVariety.End.ofHom (AbelianVariety.Hom.baseChange
            (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) T)) =
        ∑ᶠ s, ((𝒥.baseChange E).baseChange T).autAction ℂ_[p] y₀' (τ' s) := by
  set c₁ := SmoothProjCurve.curveTowerIso E ℂ_[p] D
  set c₂ := SmoothProjCurve.curveTowerIso T ℂ_[p] (D.baseChangeCurve E)
  -- `τ_s` conjugated to `(D_E)_{ℂ_p}` and to `((D_E)_T)_{ℂ_p}`
  let τE : M → Aut ((D.baseChangeCurve E).baseChange ℂ_[p]) := fun s ↦ c₁ ≪≫ τ s ≪≫ c₁.symm
  let τ' : M → Aut (((D.baseChangeCurve E).baseChangeCurve T).baseChange ℂ_[p]) :=
    fun s ↦ c₂ ≪≫ τE s ≪≫ c₂.symm
  have eE : ∀ s, (τE s).hom = c₁.hom ≫ (τ s).hom ≫ c₁.inv := fun s ↦ rfl
  have e' : ∀ s, (τ' s).hom = c₂.hom ≫ (τE s).hom ≫ c₂.inv := fun s ↦ rfl
  refine ⟨τ', y₀ ≫ c₁.inv ≫ c₂.inv, fun s ↦ ?_, ?_⟩
  · rw [e', eE]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (hτ s)]
  -- compare both sides on `J_{ℂ_p}`, through `((J_E)_T)_{ℂ_p} ≅ (J_E)_{ℂ_p} ≅ J_{ℂ_p}`
  let i : ((𝒥.baseChange E).baseChange T).J.baseChange ℂ_[p] ≅ 𝒥.J.baseChange ℂ_[p] :=
    avTowerIso T ℂ_[p] (𝒥.baseChange E).J ≪≫ avTowerIso E ℂ_[p] 𝒥.J
  have key : ∀ x y, AbelianVariety.End.congr i x = y ↔
      AbelianVariety.End.toHom x ≫ i.hom = i.hom ≫ AbelianVariety.End.toHom y := fun x y ↦ by
    rw [← AbelianVariety.End.toHom_inj, AbelianVariety.End.toHom_congr, Iso.inv_comp_eq]
  have h1 : AbelianVariety.End.congr i (AbelianVariety.End.baseChange
      ((𝒥.baseChange E).baseChange T).J ℂ_[p] (AbelianVariety.End.ofHom
        (AbelianVariety.Hom.baseChange (AbelianVariety.Hom.baseChange
          (AbelianVariety.End.toHom ν) E) T))) = AbelianVariety.End.baseChange 𝒥.J ℂ_[p] ν := by
    rw [key, AbelianVariety.End.toHom_baseChange, AbelianVariety.End.toHom_baseChange,
      AbelianVariety.End.toHom_ofHom]
    simp only [i, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (hom_baseChange_baseChange_comp_avTowerIso_hom (K := T) (Ω := ℂ_[p])
        (A := (𝒥.baseChange E).J)
        (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E)),
      hom_baseChange_baseChange_comp_avTowerIso_hom]
  have h2 : ∀ s, AbelianVariety.End.congr i
      (((𝒥.baseChange E).baseChange T).autAction ℂ_[p] (y₀ ≫ c₁.inv ≫ c₂.inv) (τ' s)) =
        𝒥.autAction ℂ_[p] y₀ (τ s) := fun s ↦ by
    rw [key]
    simp only [i, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (SmoothProjCurve.AbelJacobiSystem.autAction_baseChange_avTowerIso
        (𝒥.baseChange E) T ℂ_[p] _ (y₀ ≫ c₁.inv) (τ' s) (τE s) (by
          rw [e']
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])),
      SmoothProjCurve.AbelJacobiSystem.autAction_baseChange_avTowerIso 𝒥 E ℂ_[p] _ y₀ (τE s)
        (τ s) (by
          rw [eE]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])]
  apply (AbelianVariety.End.congr i).injective
  rw [h1, hν, AddEquivClass.map_finsum (AbelianVariety.End.congr i)]
  exact finsum_congr fun s ↦ (h2 s).symm

omit [Fintype I] in
/-- Flatness and monomorphy of a morphism are kept under composition with two isomorphisms. -/
private theorem flat_mono_comp_iso {S : Scheme.{0}} {X Y Z W : Over S} (f : X ⟶ Y) (e₁ : Y ≅ Z)
    (e₂ : Z ≅ W) (h : Flat f.left ∧ Mono f.left) :
    Flat (f ≫ e₁.hom ≫ e₂.hom).left ∧ Mono (f ≫ e₁.hom ≫ e₂.hom).left := by
  have := h.1
  have := h.2
  have e : (f ≫ e₁.hom ≫ e₂.hom).left = f.left ≫ ((Over.forget S).mapIso (e₁ ≪≫ e₂)).hom := by
    simp
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

omit [Fintype I] in
/-- Two families of splittings, indexed by the indices where `q` holds and where it fails, glue to
one family indexed by all indices. -/
private theorem exists_splitting_dite {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    [BraidedCategory 𝒞] {Idx : Type} [Fintype Idx] (q : Idx → Prop) [DecidablePred q] {Y : 𝒞}
    [GrpObj Y] [IsCommMonObj Y] {Z : Idx → 𝒞} [∀ i, MonObj (Z i)]
    (φT : ∀ i : {i // q i}, Y ⟶ Z i) (ψT : ∀ i : {i // q i}, Z i ⟶ Y)
    (hφT : ∀ i, IsMonHom (φT i)) (hψT : ∀ i, IsMonHom (ψT i))
    (hprodT : ∏ i, (φT i ≫ ψT i) = 𝟙 Y)
    (φ0 : ∀ i : {i // ¬ q i}, Y ⟶ Z i) (ψ0 : ∀ i : {i // ¬ q i}, Z i ⟶ Y)
    (hφ0 : ∀ i, IsMonHom (φ0 i)) (hψ0 : ∀ i, IsMonHom (ψ0 i)) (h10 : ∀ i, φ0 i ≫ ψ0 i = 1) :
    ∃ (φ : ∀ i, Y ⟶ Z i) (ψ : ∀ i, Z i ⟶ Y), (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧
      ∏ i, (φ i ≫ ψ i) = 𝟙 Y ∧ (∀ i (h : q i), φ i = φT ⟨i, h⟩ ∧ ψ i = ψT ⟨i, h⟩) ∧
      ∀ i (h : ¬ q i), φ i = φ0 ⟨i, h⟩ ∧ ψ i = ψ0 ⟨i, h⟩ := by
  let φ : ∀ i, Y ⟶ Z i := fun i => if h : q i then φT ⟨i, h⟩ else φ0 ⟨i, h⟩
  let ψ : ∀ i, Z i ⟶ Y := fun i => if h : q i then ψT ⟨i, h⟩ else ψ0 ⟨i, h⟩
  have hT : ∀ i (h : q i), φ i = φT ⟨i, h⟩ ∧ ψ i = ψT ⟨i, h⟩ := fun i h =>
    ⟨dite_eq_left h, dite_eq_left h⟩
  have h0 : ∀ i (h : ¬ q i), φ i = φ0 ⟨i, h⟩ ∧ ψ i = ψ0 ⟨i, h⟩ := fun i h =>
    ⟨dite_eq_right h, dite_eq_right h⟩
  refine ⟨φ, ψ, fun i => ?_, fun i => ?_, ?_, hT, h0⟩
  · by_cases h : q i
    · rw [(hT i h).1]; exact hφT _
    · rw [(h0 i h).1]; exact hφ0 _
  · by_cases h : q i
    · rw [(hT i h).2]; exact hψT _
    · rw [(h0 i h).2]; exact hψ0 _
  · rw [← Fintype.prod_subtype_mul_prod_subtype q]
    have e1 : ∏ i : {i // q i}, (φ i.1 ≫ ψ i.1) = 𝟙 Y := by
      rw [← hprodT]
      exact Finset.prod_congr rfl fun i _ => by rw [(hT i.1 i.2).1, (hT i.1 i.2).2]
    have e2 : ∏ i : {i // ¬ q i}, (φ i.1 ≫ ψ i.1) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [(h0 i.1 i.2).1, (h0 i.1 i.2).2]; exact h10 i
    rw [e1, e2, mul_one]

set_option maxHeartbeats 400000 in
include hFK hηK hF hgen hηΩ hηΩη hFE hinj hκ hgenus hg hdef hηC hsc hun hjρ in
/-- `exists_goodModel_specialFibre_splitting_of_strictHenselian` when all `C_i` have positive
genus: the core `SmoothProjCurve.exists_goodModel_splitting_of_valuations` over `O_T`, transported
along `ρ`. -/
private theorem exists_goodModel_specialFibre_splitting_of_strictHenselian_pos
    (hpos : ∀ i, 0 < (letI := residueAlgebra (hw i)
      TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i)))) :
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
  classical
  -- Step 1: the function field `F_T` of `D_T` and the valuations `v_i = w_i ∩ F_T`.
  have h1 :=
    exists_functionField_strictHenselian (E := E) (hFK := hFK) (ηK := ηK) (hηK := hηK) (hF := hF)
      (hgen := hgen) (ηΩ := ηΩ) (hηΩ := hηΩ) (hηΩη := hηΩη) (hFE := hFE) (T := T)
  obtain ⟨FT, _, _, _, _, ηT, hFT, hηT, hgT, hrange, hgenT, hηΩT⟩ := h1
  have h2 :=
    valuations_functionField (E := E) (w := w) (hinj := hinj) (hw := hw) (hκ := hκ)
      (hgenus := hgenus) (hdef := hdef) (T := T) (hsc := hsc) (hun := hun) (hF := hF)
      (hFTc := hFT) (hFT := hrange) (hgenT := hgenT)
  obtain ⟨hv, hinjT, heT, hκT, hgenusT⟩ := h2
  -- The residue field of `O_T` is `κ̄_E`, along `ρ`.
  have h3 := exists_residueField_ringEquiv (E := E) (j := j) (T := T) (hsc := hsc)
    (ρ := ρ) (hjρ := hjρ)
  obtain ⟨σ, hσ⟩ := h3
  subst hσ
  let : Algebra (AlgebraicClosure (ResidueField (intSubring p E)))
      (ResidueField (intSubring p T)) := σ.symm.toRingHom.toAlgebra
  have : IsAlgClosed (ResidueField (intSubring p T)) := IsAlgClosed.of_ringEquiv _ _ σ.symm
  have hCT := fun i => exists_genericPoint_residueCurve (E := E) (w := w) (hw := hw)
    (hdef := hdef) (j := j) (C := C) (ηC := ηC) (hηC := hηC) (T := T) (hsc := hsc) (hjρ := hjρ)
    (σ := σ) (hσ := rfl) (hFT := hrange) (i := i) (hv := hv i)
  have : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hgenus
    omega
  have hsumV : ∑ i, (letI := FundamentalInequality.residueAlgebra (hv i)
      TauCeti.genus (ResidueField (intSubring p T))
        (ResidueField ((w i).comap (algebraMap FT F)))) = TauCeti.genus T FT := by
    rw [Finset.sum_congr rfl fun i _ => hgenusT i, hgT, hgenus]
  -- The core over `O_T` (`SmoothProjCurve.exists_goodModel_splitting_of_valuations`).
  have hcore :=
    SmoothProjCurve.exists_goodModel_splitting_of_valuations (O := intSubring p T)
      ((𝒥.baseChange E).baseChange T) ηT hηT hFT (by rw [hgT]; exact hg)
      (fun i => (w i).comap (algebraMap FT F)) (fun a b hab => hinjT hab) hv heT hκT
      (fun i => by rw [hgenusT i]; exact hpos i) hsumV
      (fun i => (C i).baseChangeCurve (ResidueField (intSubring p T)))
      (fun i => (𝒥C i).baseChange (ResidueField (intSubring p T)))
      (fun i => (hCT i).choose) (fun i => (hCT i).choose_spec)
  obtain ⟨𝒜, φV, ψV, hφV, hψV, hprodV, hactV⟩ := hcore
  -- Transport along `σ`.
  have h4 :=
    transport_splitting_residue σ 𝒜.sch (fun i => (𝒥C i).J) φV ψV hφV hψV hprodV
  obtain ⟨φT, ψT, hφT, hψT, hprodT, hNT⟩ := h4
  refine ⟨𝒜, φT, ψT, hφT, hψT, hprodT, ?_⟩
  intro M τ τF hτ i hfix htriv y₀ ν hν Ν hΝ
  have h5 := exists_aut_strictHenselian (E := E) (𝒥 := 𝒥) (ηΩ := ηΩ) (T := T)
    (M := M) (τ := τ) (τF := τF) (hτ := hτ) (y₀ := y₀) (ν := ν) (hν := hν)
  obtain ⟨τ', y₀', hτ', hν'⟩ := h5
  have h6 := hactV (PadicComplexInt p) (comap_padicComplexInt_intSubring T) hF hgenT _
    (flat_mono_comp_iso ηΩ (SmoothProjCurve.curveTowerIso E ℂ_[p] D).symm
      (SmoothProjCurve.curveTowerIso T ℂ_[p] (D.baseChangeCurve E)).symm hηΩ) hηΩT w
    (fun _ => rfl) hw M τ' τF hτ' i hfix htriv y₀' _ hν' Ν hΝ
  obtain ⟨h1, h2⟩ := h6
  have := hΝ.1
  exact ⟨(hNT Ν i (Nat.card M)).1 h1, (hNT Ν i (Nat.card M)).2 h2⟩

set_option maxHeartbeats 400000 in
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
  classical
  let g : I → ℕ := fun i => letI := residueAlgebra (hw i)
    TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))
  have hsumV : ∑ i : {i // 0 < g i}, g i.1 = TauCeti.genus ℂ_[p] F := by
    rw [← hgenus]
    change _ = ∑ i, g i
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < g i) (by simp) g,
      Finset.sum_filter_of_ne fun i _ h => Nat.pos_of_ne_zero h]
  -- The factors of positive genus.
  have h1 :=
    exists_goodModel_specialFibre_splitting_of_strictHenselian_pos (E := E) (𝒥 := 𝒥) (hFK := hFK)
      (ηK := ηK) (hηK := hηK) (hF := hF) (hgen := hgen) (ηΩ := ηΩ) (hηΩ := hηΩ) (hηΩη := hηΩη)
      (hFE := hFE) (I := {i // 0 < g i}) (w := fun i => w i.1)
      (hinj := fun a b h => Subtype.ext (hinj h)) (hw := fun i => hw i.1) (hκ := fun i => hκ i.1)
      (hgenus := hsumV) (hg := hg) (hdef := fun i => hdef i.1) (j := j) (C := fun i => C i.1)
      (𝒥C := fun i => 𝒥C i.1) (ηC := fun i => ηC i.1) (hηC := fun i => hηC i.1) (T := T)
      (hsc := hsc) (hun := hun) (ρ := ρ) (hjρ := hjρ) (hpos := fun i => i.2)
  obtain ⟨𝒜, φT, ψT, hφT, hψT, hprodT, hactT⟩ := h1
  -- The factors of genus `0` are zero.
  choose φ0 ψ0 hφ0 hψ0 h10 hN0 using fun i : {i // ¬ 0 < g i} =>
    exists_trivial_splitting_of_genus_eq_zero (E := E) (w := w) (hw := hw) (j := j)
      (C := C) (𝒥C := 𝒥C) (ηC := ηC) (hηC := hηC) (T := T) (hsc := hsc) (hjρ := hjρ) (i := i.1)
      (h0 := Nat.eq_zero_of_not_pos i.2)
      (Y := (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒜.sch)
  have h2 :=
    exists_splitting_dite (Y := (Over.pullback (Spec.map (CommRingCat.ofHom ρ))).obj 𝒜.sch)
      (Z := fun i => (ofTC (𝒥C i).J).sch) (fun i => 0 < g i) φT ψT hφT hψT hprodT φ0 ψ0 hφ0 hψ0 h10
  obtain ⟨φ, ψ, hφ, hψ, hprod, hTeq, h0eq⟩ := h2
  refine ⟨𝒜, φ, ψ, hφ, hψ, hprod, ?_⟩
  intro M τ τF hτ i hfix htriv y₀ ν hν Ν hΝ
  by_cases h : 0 < g i
  · rw [(hTeq i h).1, (hTeq i h).2]
    exact hactT M τ τF hτ ⟨i, h⟩ hfix htriv y₀ ν hν Ν hΝ
  · have := hΝ.1
    rw [(h0eq i h).1, (h0eq i h).2]
    exact hN0 ⟨i, h⟩ _ (Nat.card M)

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
