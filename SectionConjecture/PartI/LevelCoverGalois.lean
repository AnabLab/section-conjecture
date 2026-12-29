import SectionConjecture.PartI.CoverQuotientFunctionField
import SectionConjecture.PartI.LevelCoverDeck
import SectionConjecture.PartI.TensorFractionGalois

/-!
# `K̄ · F_n` over `B_U`, and its constant extension

Steps of `CoverTower.exists_isFractionRing_zQuotient_centre` (`LevelCoverZQuotient.lean`; draft
§5, splitglobal.tex l.141–151 and l.174–183; splitlocal.tex l.52–60). Let `U ⊆ Δ` be a subgroup and
`B_U = L_U ∩ K̄ · F_n` (`levelCoverField`).

* `exists_algEquiv_levelCoverField`, `isGalois_levelCoverField` and
  `exists_mem_geomPreimage_of_algEquiv`: `K̄ · F_n` is Galois over `B_U`, with group the
  restrictions of the elements of `Gal(Ω/F)` over `U` (as in
  `exists_mem_geomPreimage_of_restrict_eq`).
* `CoverTower.specMap_tensorFractionAut_comp_towerIso`: such a restriction acts on the function
  field `Frac(Ω ⊗_{K̄} K̄ · F_n)` of `C_{n,Ω}` as the base change of its deck transformation.
* `tensorCentre_eq_pointOfScalarTower_comp`: the centres of places under a map of curves
  compatible with an embedding of function fields over `Ω`.
* `SmoothProjCurve.exists_isFunctionField_tensor`: a fraction field of `k ⊗_K K(X)`, as a function
  field over `k`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped TensorProduct

local notation "k̄" => AlgebraicClosure

/-! ### `K̄ · F_n` over `B_U` -/

section Galois

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {p : ℕ} [Fact p.Prime]
  (hF : IsCurveFunctionField K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
  (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
  (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
  (hE : IsCurveFunctionField K (coverField f p n)) (U : Subgroup (GeomProP K F p))

include hF hcont hres hab in
/-- **The restriction to `K̄ · F_n` of an element over `U` is an automorphism over `B_U`**: it maps
`K̄ · F_n` to itself (`exists_algEquiv_coverGeomField`) and fixes `L_U`. -/
theorem exists_algEquiv_levelCoverField {σ : Gal(Ω F/F)} (hσ : σ ∈ geomPreimage K F p U) :
    ∃ δ : coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n,
      ∀ z, (δ z : Ω F) = σ z := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_coverGeomField hF hcont hres hab
    (geomPreimage_le_ker_res U hσ)
  refine ⟨{ φ.toRingEquiv with commutes' := fun b ↦ Subtype.ext ?_ }, hφ⟩
  have hb : (b : Ω F) ∈ levelField U := (IntermediateField.mem_inf.mp b.2).1
  exact (hφ _).trans ((IntermediateField.mem_fixedField_iff _ _).mp hb σ hσ)

include hF hcont hres hab in
/-- The restrictions to `K̄ · F_n` of the elements over `U` form a subgroup of
`Aut(K̄ · F_n / B_U)` with fixed field `B_U`. -/
private theorem exists_subgroup_fixedField_eq_bot :
    ∃ S : Subgroup (coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n),
      (∀ δ ∈ S, ∃ σ ∈ geomPreimage K F p U, ∀ z, (δ z : Ω F) = σ z) ∧
        IntermediateField.fixedField S = ⊥ := by
  let S : Subgroup (coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n) :=
    { carrier := {δ | ∃ σ ∈ geomPreimage K F p U, ∀ z, (δ z : Ω F) = σ z}
      mul_mem' := by
        rintro δ₁ δ₂ ⟨σ₁, hσ₁, h₁⟩ ⟨σ₂, hσ₂, h₂⟩
        exact ⟨σ₁ * σ₂, mul_mem hσ₁ hσ₂, fun z ↦ by
          rw [AlgEquiv.mul_apply, h₁, h₂, AlgEquiv.mul_apply]⟩
      one_mem' := ⟨1, one_mem _, fun _ ↦ rfl⟩
      inv_mem' := by
        rintro δ ⟨σ, hσ, h⟩
        refine ⟨σ⁻¹, inv_mem hσ, fun z ↦ ?_⟩
        have h' := h (δ⁻¹ z)
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h'
        rw [h', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  refine ⟨S, fun _ h ↦ h, eq_bot_iff.mpr fun x hx ↦ IntermediateField.mem_bot.mpr ?_⟩
  have hxL : (x : Ω F) ∈ levelField U := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
    obtain ⟨δ, hδ⟩ := exists_algEquiv_levelCoverField hF hcont hres hab U hσ
    rw [← hδ]
    exact congrArg Subtype.val
      ((IntermediateField.mem_fixedField_iff _ _).mp hx δ ⟨σ, hσ, hδ⟩)
  exact ⟨⟨x, IntermediateField.mem_inf.mpr ⟨hxL, x.2⟩⟩, rfl⟩

include hF hcont hres hab hE in
/-- **`K̄ · F_n` is Galois over `B_U`** (draft §5, splitglobal.tex l.174–183): `B_U` is the fixed
field of the restrictions of the elements over `U` (Artin's theorem,
`IsGalois.of_fixedField_eq_bot`). -/
theorem isGalois_levelCoverField : IsGalois (levelCoverField f p n U) (coverGeomField f p n) := by
  have := finiteDimensional_levelCoverField (U := U) hE
  obtain ⟨S, -, hS⟩ := exists_subgroup_fixedField_eq_bot hF hcont hres hab U
  exact IsGalois.of_fixedField_eq_bot _ _
    (eq_bot_iff.mpr ((IntermediateField.fixedField_le le_top).trans hS.le))

include hF hcont hres hab hE in
/-- **Every automorphism of `K̄ · F_n` over `B_U` is the restriction of an element over `U`**: the
restrictions form a subgroup with fixed field `B_U`, hence the whole Galois group
(`IntermediateField.fixingSubgroup_fixedField`). -/
theorem exists_mem_geomPreimage_of_algEquiv
    (δ : coverGeomField f p n ≃ₐ[levelCoverField f p n U] coverGeomField f p n) :
    ∃ σ ∈ geomPreimage K F p U, ∀ z, (δ z : Ω F) = σ z := by
  have := finiteDimensional_levelCoverField (U := U) hE
  have := isGalois_levelCoverField hF hcont hres hab hE U
  obtain ⟨S, hSσ, hS⟩ := exists_subgroup_fixedField_eq_bot hF hcont hres hab U
  have h := IntermediateField.fixingSubgroup_fixedField S
  rw [hS, IntermediateField.fixingSubgroup_bot] at h
  exact hSσ δ (h ▸ Subgroup.mem_top δ)

end Galois

/-! ### The deck transformations on the function field of `C_{n,Ω'}` -/

section Deck

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ}
  [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] k̄ K) {k : Type} [Field k]
  [Algebra K k] {Ω' : Type} [Field Ω'] [Algebra k Ω'] [Algebra K Ω'] [IsScalarTower K k Ω']
  [Algebra (Kbar K F) Ω'] [IsScalarTower K (Kbar K F) Ω']

/-- **A restriction of `σ` acts on the function field of `C_{n,Ω'}` as the deck transformation of
`σ`** (draft §5, splitglobal.tex l.141–151 and l.174–183). Let `σ ∈ Gal(Ω_F/F)` move the generic
point of `C_{n,K̄}` by `g`, as in `CoverTower.IsDeckLevel`, let `δ` be the restriction of `σ` to
`K̄ · F_n`, and `σ'` an automorphism of `(C_{n,k})_{Ω'}` over `g` along `Kbar K F → Ω'`
(`SmoothProjCurve.exists_aut_baseChange`). Let `M = Frac(Ω' ⊗_{K̄} K̄ · F_n)`, the function field of
`C_{n,Ω'}` (`ConstantExtension.tensorGenericPoint`, twice). Then `tensorFractionAut δ` moves the
generic point of `C_{n,Ω'}`, read in `(C_{n,k})_{Ω'}`, by `σ'`.

Indeed `δ` moves the generic point of `C_{n, Kbar K F}` by the transport `g'` of `g`
(`CoverTower.specMap_tensorGenericPoint_baseChangeTransport`), so `tensorFractionAut δ` moves its
base change by `g'_{Ω'}` (`specMap_tensorFractionAut_tensorGenericPoint`). Under
`(C_{n,K̄})_{Ω'} ≅ C_{n,Ω'} ≅ (C_{n,k})_{Ω'}` (`towerIso`), `g'_{Ω'}` and `σ'` both lie over `g`
on `C_{n, k̄ K}`, and maps into `C_{n,Ω'}` are determined by their projections to `C_{n, k̄ K}`
(`isPullback_baseChangeProj`). -/
theorem CoverTower.specMap_tensorFractionAut_comp_towerIso (n : ℕ)
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    {M : Type} [Field M] [Algebra Ω' M] [Algebra (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsScalarTower Ω' (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsFractionRing (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    {σ : Gal(Ω F/F)} {g : Aut ((𝒞.C n).baseChange (k̄ K))}
    (hg : baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
        (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
          (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫ g.hom.left)
    (δ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n) (hδ : ∀ z, (δ z : Ω F) = σ z)
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω'))
    (hσ' : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω' (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
          ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom) =
      (SmoothProjCurve.curveTowerIso k Ω' (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
          ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom) ≫ g.hom.left) :
    SAV.specMap (tensorFractionAut Ω' M δ).toAlgHom ≫
        ConstantExtension.tensorGenericPoint (k := Ω') (L := M)
          (ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
            (𝒞.ηC n)) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫
          (towerIso k Ω' (𝒞.C n).toOver).inv =
      ConstantExtension.tensorGenericPoint (k := Ω') (L := M)
          (ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
            (𝒞.ηC n)) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫
          (towerIso k Ω' (𝒞.C n).toOver).inv ≫ σ'.hom := by
  -- `δ` moves the generic point of `C_{n, Kbar K F}` by the transport of `g`.
  have hφ (z : coverGeomField f p n) : (δ.symm z : Ω F) = σ⁻¹ z := by
    have h := hδ (δ.symm z)
    rw [AlgEquiv.apply_symm_apply] at h
    rw [h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hgen := 𝒞.specMap_tensorGenericPoint_baseChangeTransport ι n hg δ.symm hφ
  have hηE : SAV.specMap δ.toAlgHom ≫ ConstantExtension.tensorGenericPoint (k := Kbar K F)
      (L := coverGeomField f p n) (𝒞.ηC n) =
        ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
          (𝒞.ηC n) ≫ SmoothProjCurve.baseChangeTransport (𝒞.C n).toOver ι g.hom := by
    conv_lhs => rw [← hgen]
    rw [← Category.assoc, ← SAV.specMap_comp]
    change SAV.specMap (δ.toAlgHom.comp δ.symm.toAlgHom) ≫ _ = _
    rw [AlgEquiv.comp_symm, SAV.specMap_id, Category.id_comp]
  have hM := specMap_tensorFractionAut_tensorGenericPoint (k := Ω') (M := M)
    (X := (𝒞.C n).baseChangeCurve (Kbar K F)) _ δ hηE
  -- The base change of the transport and `σ'` lie over `g` on `C_{n, k̄ K}`.
  have hP : (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom.left ≫
      SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
        ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom) =
        bcFst Ω' ((baseChangeOver K (Kbar K F)).obj (𝒞.C n).toOver) ≫
          SmoothProjCurve.baseChangeProj (𝒞.C n).toOver ι.symm.toAlgHom := by
    rw [← SmoothProjCurve.baseChangeProj_comp, ← Category.assoc,
      towerIso_hom_baseChangeProj (Kbar K F) Ω']
  have hσ'' : σ'.hom.left ≫ (towerIso k Ω' (𝒞.C n).toOver).hom.left ≫
      SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
        ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom) =
      (towerIso k Ω' (𝒞.C n).toOver).hom.left ≫ SmoothProjCurve.baseChangeProj (𝒞.C n).toOver
        ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom) ≫ g.hom.left := hσ'
  have key : ((baseChangeOver (Kbar K F) Ω').map
      (SmoothProjCurve.baseChangeTransport (𝒞.C n).toOver ι g.hom) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom).left =
      ((towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫ (towerIso k Ω' (𝒞.C n).toOver).inv ≫
        σ'.hom ≫ (towerIso k Ω' (𝒞.C n).toOver).hom).left := by
    apply (isPullback_baseChangeProj (𝒞.C n).toOver
      ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom)).hom_ext
    · simp only [Over.comp_left, Category.assoc]
      rw [hσ'', ← Category.assoc (towerIso k Ω' (𝒞.C n).toOver).inv.left, ← Over.comp_left,
        Iso.inv_hom_id, Over.id_left, Category.id_comp, reassoc_of% hP, hP, bcFst_map_assoc,
        SmoothProjCurve.baseChangeTransport_left_comp]
    · exact (Over.w _).trans (Over.w _).symm
  have hT : (baseChangeOver (Kbar K F) Ω').map
      (SmoothProjCurve.baseChangeTransport (𝒞.C n).toOver ι g.hom) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫ (towerIso k Ω' (𝒞.C n).toOver).inv =
      (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫ (towerIso k Ω' (𝒞.C n).toOver).inv ≫
        σ'.hom := by
    rw [reassoc_of% (Over.OverMorphism.ext key)]
    simp only [Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hM, hT]

/-- **A restriction of `σ` acts on the function field of `C_{n,Ω'}` as a translation** (draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `σ ∈ Gal(Ω_F/F)` lie over `Δ`, with
restriction `δ` to `K̄ · F_n`, and let `t'` be the image in `J[p^n](Ω')` of `θ_n` of the image
of `σ` in `T`. Through `χ : C_{n,k} → X_k ×_{J,[p^n]} J`, `tensorFractionAut δ` moves the generic
point of `C_{n,Ω'}` by the translation by `t'`: `σ` moves the generic point of `C_{n,K̄}` by the
deck transformation `τ_n(θ_n σ)` (`CoverTower.IsDeckLevel`), whose base change `σ'` to `Ω'`
(`SmoothProjCurve.exists_aut_baseChange`) is induced by `tensorFractionAut δ`
(`CoverTower.specMap_tensorFractionAut_comp_towerIso`) and becomes the translation by `t'`
through `χ` (`CoverTower.deck_baseChange_comp_eq_translateT`). -/
theorem CoverTower.specMap_tensorFractionAut_comp_eq_translateT [CharZero k] [IsAlgClosed Ω']
    (n : ℕ) [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    {θn : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n} (hθ : 𝒞.IsDeckLevel ι n θn)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (χ : ((𝒞.C n).baseChangeCurve k).toOver ⟶ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (hχ : χ ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    {M : Type} [Field M] [Algebra Ω' M] [Algebra (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsScalarTower Ω' (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsFractionRing (Ω' ⊗[Kbar K F] coverGeomField f p n) M] (σ : (res K F).ker)
    (δ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n)
    (hδ : ∀ z, (δ z : Ω F) = (σ : Gal(Ω F/F)) z) (t' : Torsion (𝒞.𝒥X.baseChange k) Ω' (p ^ n))
    (ht' : (t' : (ofTC (𝒞.𝒥X.baseChange k).J).Point Ω') = AV.toBaseChange (k := k)
      (ofTC 𝒞.𝒥X.J) ((ofTC 𝒞.𝒥X.J).map
        ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom)
        ((Multiplicative.toAdd (θn ((project K F p σ : GeomTate K F p) :
          TLevel (GeomProP K F p) (p ^ n))) : TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point (k̄ K)) n) :
            (ofTC 𝒞.𝒥X.J).Point (k̄ K)))) :
    SAV.specMap (tensorFractionAut Ω' M δ).toAlgHom ≫
        (ConstantExtension.tensorGenericPoint (k := Ω') (L := M)
          (ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
            (𝒞.ηC n)) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫ (towerIso k Ω' (𝒞.C n).toOver).inv ≫
          (baseChangeOver k Ω').map χ) =
      (ConstantExtension.tensorGenericPoint (k := Ω') (L := M)
          (ConstantExtension.tensorGenericPoint (k := Kbar K F) (L := coverGeomField f p n)
            (𝒞.ηC n)) ≫
        (towerIso (Kbar K F) Ω' (𝒞.C n).toOver).hom ≫ (towerIso k Ω' (𝒞.C n).toOver).inv ≫
          (baseChangeOver k Ω').map χ) ≫ translateT (𝒞.𝒥X.baseChange k) z t' := by
  obtain ⟨σ', hσ'⟩ := SmoothProjCurve.exists_aut_baseChange (k := k) (𝒞.C n)
    ((IsScalarTower.toAlgHom K (Kbar K F) Ω').comp ι.symm.toAlgHom)
    (𝒞.τ n (θn ((project K F p σ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n))))
  have hC := 𝒞.specMap_tensorFractionAut_comp_towerIso ι n (M := M) (hθ σ) δ hδ σ' hσ'
  have hT := 𝒞.deck_baseChange_comp_eq_translateT _ n χ hχ _ t' ht' σ' hσ'
  simp only [Category.assoc]
  rw [reassoc_of% hC, hT]

end Deck

/-! ### The translations by `p^b L + p^n T` as Galois automorphisms -/

section Invariants

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) {G : Type} [Group G] [TopologicalSpace G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

include s in
/-- **The translations by the image of `p^b L + p^n T` act on `Frac(Ω' ⊗_{K̄} K̄ · F_n)` as
`Gal(K̄ · F_n / B_H)`** (draft §5, splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `T t`
be automorphisms of `M = Frac(Ω' ⊗_{K̄} K̄ · F_n)` indexed by `t ∈ J[p^n](Ω')`, such that the
restriction `δ` to `K̄ · F_n` of an element `σ` over `Δ` acts as `T t'`, `t'` the image in
`J[p^n](Ω')` under `Λ' : T ≃ T_p J(Ω')` of the image of `σ` in `T` (as from
`CoverTower.specMap_tensorFractionAut_comp_eq_translateT`). Let `H ⊆ J[p^n](Ω_v)` be the image of
`p^b L' + p^n T` (`subgroupOf`, `levelSubmodule`), where `Λ'` followed by `j : Ω' → Ω_v` carries
`L` to `L'`. Then an element of `M` is fixed by the `T t` with `j(t) ∈ H` if and only if it is
fixed by `Gal(K̄ · F_n / B_H)`.

Indeed `Gal(K̄ · F_n / B_H)` consists of the restrictions of the elements over
`Δ_H = (p^b L + p^n T) ⋊ G ∩ Δ` (`exists_mem_geomPreimage_of_algEquiv`,
`inclK_mem_levelStab_gammaSubgroup`), and `Λ'` maps `p^b L + p^n T` onto the elements of `T_p J(Ω')`
whose image under `j` lies in `p^b L' + p^n T` (`map_mem_of_mem_bnSubgroup`,
`mem_bnSubgroup_of_map_mem`), while `j` is injective on `J[p^n](Ω')`. -/
theorem CoverTower.forall_torsion_fixed_iff (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hE : IsCurveFunctionField K (coverField f p n)) {k : Type} [Field k] [CharZero k]
    [Algebra K k] (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ω' Ωv : Type} [Field Ω'] [IsAlgClosed Ω']
    [Algebra k Ω'] [Algebra (Kbar K F) Ω'] [Field Ωv] [Algebra k Ωv] {V : ValuationSubring Ωv}
    (hV : V.comap (algebraMap k Ωv) = O) (j : Ω' →ₐ[k] Ωv)
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (Λ' : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
      tate (𝒞.𝒥X.baseChange k) Ω' p)
    (hLΛ : ∀ t, t ∈ L ↔
      ((Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j (Λ' (Additive.ofMul t))) :
        tate (𝒞.𝒥X.baseChange k) Ωv p) ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (b : ℕ) {M : Type} [Field M] [Algebra Ω' M]
    [Algebra (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsScalarTower Ω' (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    [IsFractionRing (Ω' ⊗[Kbar K F] coverGeomField f p n) M]
    (T : Torsion (𝒞.𝒥X.baseChange k) Ω' (p ^ n) → (M ≃ₐ[Ω'] M))
    (hT : ∀ (σ : (res K F).ker) (δ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n),
      (∀ z, (δ z : Ω F) = (σ : Gal(Ω F/F)) z) →
        T (TateModule.proj n (Λ' (Additive.ofMul (project K F p σ : GeomTate K F p)))) =
          tensorFractionAut Ω' M δ) (x : M) :
    (∀ t, torsionAlgHom (𝒞.𝒥X.baseChange k) k j (p ^ n) t ∈
        subgroupOf (𝒞.𝒥X.baseChange k) p (levelSubmodule (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n) n →
          T t x = x) ↔
      ∀ δ : coverGeomField f p n ≃ₐ[levelCoverField f p n
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))] coverGeomField f p n,
        tensorFractionAut Ω' M (δ.restrictScalars (Kbar K F)) x = x := by
  classical
  let Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
      tate (𝒞.𝒥X.baseChange k) Ωv p :=
    Λ'.trans (Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j).toAddEquiv
  -- `d ∈ Δ_H` exactly when the image of `d` in `T` lies in `p^b L + p^n T`.
  have hmemU (d : GeomProP K F p) :
      d ∈ geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n) ↔
        (d : TopologicalAbelianization (GeomProP K F p)) ∈ bnSubgroup p L b n :=
    inclK_mem_levelStab_gammaSubgroup (s.comap ιG hιc) (isImageStable_bnSubgroup hL b n) d
  -- `j` on the torsion points.
  have hj (u : tate (𝒞.𝒥X.baseChange k) Ω' p) :
      torsionAlgHom (𝒞.𝒥X.baseChange k) k j (p ^ n) (TateModule.proj n u) =
        TateModule.proj n (Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j u) := rfl
  have hjinj : Function.Injective (torsionAlgHom (𝒞.𝒥X.baseChange k) k j (p ^ n)) :=
    fun t₁ t₂ h ↦ Subtype.ext (SAV.AbVar.map_injective _ _ (congrArg Subtype.val h))
  constructor
  · intro hx δ
    obtain ⟨σ, hσ, hδσ⟩ := exists_mem_geomPreimage_of_algEquiv hF hcont hres hab hE _ δ
    have hbn := (hmemU _).mp (project_mem_of_mem_geomPreimage _ hσ)
    have hmem : Λ (Additive.ofMul _) ∈ levelSubmodule (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n :=
      map_mem_of_mem_bnSubgroup Λ hLΛ b n rfl hbn
    rw [← hT ⟨σ, geomPreimage_le_ker_res _ hσ⟩ (δ.restrictScalars (Kbar K F)) hδσ]
    refine hx _ ?_
    rw [hj]
    exact AddSubgroup.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro hx t ht
    obtain ⟨w, hw, hwt⟩ := AddSubgroup.mem_map.mp ht
    obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective (Additive.toMul (Λ.symm w))
    obtain ⟨σ, rfl⟩ := project_surjective K F p d
    have hΛ : Λ (Additive.ofMul (project K F p σ : GeomTate K F p)) = w := by
      rw [hd, ofMul_toMul, AddEquiv.apply_symm_apply]
    have hbn : ((project K F p σ : GeomProP K F p) : TopologicalAbelianization (GeomProP K F p)) ∈
        bnSubgroup p L b n :=
      mem_bnSubgroup_of_map_mem Λ hLΛ b n rfl (hΛ ▸ hw)
    obtain ⟨δ, hδ⟩ := exists_algEquiv_levelCoverField hF hcont hres hab _
      ((mem_geomPreimage _).mpr ⟨σ.2, (hmemU _).mpr hbn⟩)
    have ht' : TateModule.proj n (Λ' (Additive.ofMul (project K F p σ : GeomTate K F p))) = t := by
      apply hjinj
      rw [hj, ← hwt, ← hΛ]
      rfl
    rw [← ht', hT σ (δ.restrictScalars (Kbar K F)) hδ]
    exact hx δ

end Invariants

/-! ### Centres of places along a map of function fields -/

section Centre

open CategoryTheory.Limits

/-- A map of valuation rings `A → A'` induced by `f : F → F'` with `A = f⁻¹(A')` is local. -/
private theorem isLocalHom_codRestrict {F F' : Type} [Field F] [Field F'] (f : F →+* F')
    {A : ValuationSubring F} {A' : ValuationSubring F'} (h : ∀ x, x ∈ A ↔ f x ∈ A') :
    IsLocalHom ((f.comp A.subtype).codRestrict A' fun x ↦ (h x).mp x.2) := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨u, hu⟩ := ha
  have hu' : ((u : A') : F') = f a := congrArg Subtype.val hu
  have hne : (a : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu'
    exact u.ne_zero (Subtype.ext hu')
  have h1 : ((u⁻¹ : A'ˣ) : F') * f a = 1 := by
    rw [← hu']
    exact congrArg Subtype.val u.inv_mul
  have hinv : (a : F)⁻¹ ∈ A := (h _).mpr (by
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_left h1]
    exact ((u⁻¹ : A'ˣ) : A').2)
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hne))

variable {K E₀ Kb E k Ω M EZ LZ : Type} [Field K] [Field E₀] [Algebra K E₀] [Field Kb]
  [Algebra K Kb] [IsAlgClosed Kb] [Field E] [Algebra Kb E] [Algebra (Kb ⊗[K] E₀) E]
  [IsScalarTower Kb (Kb ⊗[K] E₀) E] [Field k] [Algebra K k] [Field Ω] [IsAlgClosed Ω]
  [Algebra Kb Ω] [Algebra K Ω] [IsScalarTower K Kb Ω] [Algebra k Ω] [IsScalarTower K k Ω]
  [Field M] [Algebra Ω M] [Algebra (Ω ⊗[Kb] E) M] [IsScalarTower Ω (Ω ⊗[Kb] E) M] [Field EZ]
  [Algebra k EZ] [Field LZ] [Algebra Ω LZ] [Algebra (Ω ⊗[k] EZ) LZ]
  [IsScalarTower Ω (Ω ⊗[k] EZ) LZ]

/-- **Centres of places along a map of function fields** (valuative criteria: R. Hartshorne,
*Algebraic geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter II, Theorems 4.3
and 4.7). Let `η₀ : Spec E₀ → X` be a point of a curve over `K`, `E` a field over `K̄ ⊗_K E₀` for an
algebraically closed `K̄ ⊇ K`, `M` a field over `Ω ⊗_{K̄} E` for an algebraically closed `Ω ⊇ K̄`,
and `η_Z : Spec E_Z → Z` a point of a curve over `k`, with `L_Z` a field over `Ω ⊗_k E_Z`. Let
`π : X_k → Z` and `β : L_Z → M` be compatible with the induced points of `X_Ω`, read in `(X_k)_Ω`
(`towerIso`), and of `Z_Ω`. If a place `Q` of `L_Z` is the restriction along `β` of a place `Q'`
of `M` prolonging a place `R` of `E`, then the centre of `Q` on `Z` is the image under `π` of the
centre of `R` on `X`, read over `Ω`.

The lift to `𝒪_{Q'}` of the point of `(X_{K̄})_Ω` is the lift to `𝒪_R` of the point of `X_{K̄}`,
along `𝒪_R → 𝒪_{Q'}`; composed with `π_Ω` it is the lift for `Q`, along `𝒪_Q → 𝒪_{Q'}`, as `Z_Ω`
is separated (`valuativeLift_unique`). Both maps of valuation rings are local, and two local maps
`𝒪_R → Ω` over `K̄` agree, since `𝒪_R = K̄ + 𝔪_R`. -/
theorem tensorCentre_eq_pointOfScalarTower_comp {X : SmoothProjCurve K}
    (η₀ : SAV.spec K E₀ ⟶ X.toOver) (hE : TauCeti.IsFunctionField Kb E)
    (hM : TauCeti.IsFunctionField Ω M) {Z : SmoothProjCurve k} (ηZ : SAV.spec k EZ ⟶ Z.toOver)
    (hLZ : TauCeti.IsFunctionField Ω LZ) (π : (X.baseChangeCurve k).toOver ⟶ Z.toOver)
    (β : LZ →ₐ[Ω] M)
    (hβ : ConstantExtension.tensorGenericPoint (k := Ω) (L := M)
          (ConstantExtension.tensorGenericPoint (k := Kb) (L := E) η₀) ≫
        (towerIso Kb Ω X.toOver).hom ≫ (towerIso k Ω X.toOver).inv ≫
          (baseChangeOver k Ω).map π =
      SAV.specMap β ≫ ConstantExtension.tensorGenericPoint (k := Ω) (L := LZ) ηZ)
    {R : TauCeti.Place Kb E} {Q' : TauCeti.Place Ω M}
    (hQ' : ConstantExtension.IsConstantPlace R Q') {Q : TauCeti.Place Ω LZ}
    (hQ : ∀ y, y ∈ Q.integers ↔ β y ∈ Q'.integers) :
    ConstantExtension.tensorCentre ηZ hLZ Q =
      pointOfScalarTower (E := k) (SAV.specMap (IsScalarTower.toAlgHom K Kb Ω) ≫
        ConstantExtension.tensorCentre η₀ hE R) ≫ π := by
  classical
  have : IsProper (X.baseChange Kb).hom := (X.baseChangeModel Kb).proper
  have : IsProper (Z.baseChange Ω).hom := (Z.baseChangeModel Ω).proper
  -- The lift for `R` and its residue map.
  obtain ⟨lR, hlR⟩ := exists_valuativeLift R.integers
    (ConstantExtension.tensorGenericPoint (k := Kb) (L := E) η₀)
  obtain ⟨rR, hrR⟩ := ConstantExtension.exists_isLocalHom_residue hE R
  have hcR := ConstantExtension.tensorCentre_left_eq η₀ hE R lR hlR rR hrR
  -- `𝒪_R → 𝒪_{Q'}` and `𝒪_Q → 𝒪_{Q'}`.
  let jR : R.integers →+* Q'.integers :=
    ((ConstantExtension.inc (K := Kb) Ω M).comp R.integers.subtype).codRestrict Q'.integers
      fun x ↦ (hQ' x).mpr x.2
  have hjR : IsLocalHom jR := isLocalHom_codRestrict _ fun x ↦ (hQ' x).symm
  let jQ : Q.integers →ₐ[Ω] Q'.integers :=
    { toRingHom := (β.toRingHom.comp Q.integers.subtype).codRestrict Q'.integers
        fun y ↦ (hQ y).mp y.2
      commutes' := fun c ↦ Subtype.ext (β.commutes c) }
  have hjQ : IsLocalHom jQ.toRingHom := isLocalHom_codRestrict β.toRingHom hQ
  have hinc (c : Kb) : ConstantExtension.inc (K := Kb) Ω M (algebraMap Kb E c) =
      algebraMap Ω M (algebraMap Kb Ω c) := by
    change algebraMap (Ω ⊗[Kb] E) M (Algebra.TensorProduct.includeRight (algebraMap Kb E c)) = _
    rw [Algebra.TensorProduct.includeRight.commutes, IsScalarTower.algebraMap_apply Kb Ω
      (Ω ⊗[Kb] E), ← IsScalarTower.algebraMap_apply Ω (Ω ⊗[Kb] E) M]
  have hjRc : jR.comp (algebraMap Kb R.integers) =
      (algebraMap Ω Q'.integers).comp (algebraMap Kb Ω) :=
    RingHom.ext fun c ↦ Subtype.ext (hinc c)
  -- The residue maps of `𝒪_R → 𝒪_{Q'}` agree.
  obtain ⟨rQ', hrQ'⟩ := ConstantExtension.exists_isLocalHom_residue hM Q'
  have hres : rQ'.toRingHom.comp jR = (algebraMap Kb Ω).comp rR.toRingHom := by
    ext a
    set c := rR a
    have h0 : rR (a - algebraMap Kb R.integers c) = 0 := by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hnu : ¬ IsUnit (a - algebraMap Kb R.integers c) := fun h ↦
      not_isUnit_zero (h0 ▸ h.map rR.toRingHom)
    have h1 : rQ' (jR (a - algebraMap Kb R.integers c)) = 0 := by
      by_contra hne
      exact hnu (IsLocalHom.map_nonunit (f := jR) _
        (IsLocalHom.map_nonunit (f := rQ'.toRingHom) _ (isUnit_iff_ne_zero.mpr hne)))
    rw [map_sub, map_sub, sub_eq_zero, ← RingHom.comp_apply jR, hjRc, RingHom.comp_apply,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  -- The lift for `Q'` of the generic point of `(X_{K̄})_Ω`.
  have hw : (Spec.map (CommRingCat.ofHom jR) ≫ lR.left) ≫
      ((baseChangeOver K Kb).obj X.toOver).hom =
        Spec.map (CommRingCat.ofHom (algebraMap Ω Q'.integers)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Kb Ω)) := by
    rw [Category.assoc, Over.w lR]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hjRc]
  let l' : SAV.spec Ω Q'.integers ⟶
      (baseChangeOver Kb Ω).obj ((baseChangeOver K Kb).obj X.toOver) :=
    Over.homMk (pullback.lift _ _ hw) (pullback.lift_snd _ _ _)
  have hl' : SAV.specMap (IsScalarTower.toAlgHom Ω Q'.integers M) ≫ l' =
      ConstantExtension.tensorGenericPoint (k := Ω) (L := M)
        (ConstantExtension.tensorGenericPoint (k := Kb) (L := E) η₀) := by
    ext1
    apply bc_ext (L := Ω)
    · have h₁ := ConstantExtension.tensorGenericPoint_left_fst (k := Ω) (L := M)
        (X := X.baseChangeCurve Kb) (ConstantExtension.tensorGenericPoint (k := Kb) (L := E) η₀)
      have h₂ : Spec.map (CommRingCat.ofHom (algebraMap R.integers E)) ≫ lR.left =
          (ConstantExtension.tensorGenericPoint (k := Kb) (L := E) η₀).left :=
        congrArg Over.Hom.left hlR
      refine Eq.trans ?_ h₁.symm
      change Spec.map (CommRingCat.ofHom (algebraMap Q'.integers M)) ≫ pullback.lift _ _ hw ≫
        pullback.fst _ _ = _
      rw [pullback.lift_fst, ← h₂, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
    · exact (Over.w _).trans (Over.w _).symm
  -- The lift for `Q`.
  obtain ⟨lQ, hlQ⟩ := exists_valuativeLift Q.integers
    (ConstantExtension.tensorGenericPoint (k := Ω) (L := LZ) ηZ)
  have hlift : SAV.specMap jQ ≫ lQ = l' ≫ (towerIso Kb Ω X.toOver).hom ≫
      (towerIso k Ω X.toOver).inv ≫ (baseChangeOver k Ω).map π := by
    refine valuativeLift_unique Q'.integers ?_
    rw [reassoc_of% hl', hβ, ← Category.assoc, ← SAV.specMap_comp, ← hlQ, ← Category.assoc,
      ← SAV.specMap_comp]
    rfl
  have hloc : IsLocalHom (rQ'.comp jQ).toRingHom := by
    have : IsLocalHom rQ'.toRingHom := hrQ'
    exact RingHom.isLocalHom_comp rQ'.toRingHom jQ.toRingHom
  have hcQ := ConstantExtension.tensorCentre_left_eq ηZ hLZ Q lQ hlQ (rQ'.comp jQ) hloc
  have hL : (SAV.specMap jQ).left ≫ lQ.left = (l' ≫ (towerIso Kb Ω X.toOver).hom ≫
      (towerIso k Ω X.toOver).inv ≫ (baseChangeOver k Ω).map π).left := by
    rw [← Over.comp_left, hlift]
  -- Compare both sides in `Z`, through `X_k`.
  ext1
  rw [hcQ, SAV.specMap_comp, Over.comp_left, Category.assoc, reassoc_of% hL]
  simp only [Over.comp_left, Category.assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ ((baseChangeOver k Ω).map π).left ≫ bcFst Ω Z.toOver =
    baseChangePoint (IsScalarTower.toAlgHom K k Ω) _ ≫ π.left
  rw [bcFst_map]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  apply bc_ext (L := k)
  · simp only [Category.assoc]
    rw [towerIso_inv_fst, towerIso_hom_fst]
    change _ ≫ pullback.lift _ _ hw ≫ pullback.fst _ _ ≫ _ = _
    rw [pullback.lift_fst_assoc]
    simp only [baseChangePoint, pullback.lift_fst, Over.comp_left]
    have e₁ : (SAV.specMap rQ').left = Spec.map (CommRingCat.ofHom rQ'.toRingHom) := rfl
    have e₂ : (SAV.specMap (IsScalarTower.toAlgHom K Kb Ω)).left =
        Spec.map (CommRingCat.ofHom (algebraMap Kb Ω)) := rfl
    have e₃ : (SAV.specMap rR).left = Spec.map (CommRingCat.ofHom rR.toRingHom) := rfl
    rw [hcR]
    simp only [Category.assoc]
    rw [e₁, e₂, e₃, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hres]
    rfl
  · have hw' := Over.w (SAV.specMap rQ' ≫ l' ≫ (towerIso Kb Ω X.toOver).hom ≫
      (towerIso k Ω X.toOver).inv)
    simp only [Over.comp_left, Category.assoc] at hw'
    simp only [Category.assoc]
    rw [bcFst_hom, reassoc_of% hw']
    simp only [baseChangePoint]
    rw [show ((baseChangeOver K k).obj X.toOver).hom = pullback.snd _ _ from rfl,
      pullback.lift_snd]
    simp only [SAV.spec, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id,
      Spec.map_id]
    rfl

end Centre

/-! ### A function field of a base change -/

/-- **A function field of `X_k`.** For a generic point `η : Spec E → X` of a curve `X/K` (a flat
monomorphism from the spectrum of a field) and a field `k/K`, some fraction field `M` of `k ⊗_K E`
is a function field over `k` (`SmoothProjCurve.isFunctionField_tensor`, for
`M = Frac(k ⊗_K E)`). -/
theorem SmoothProjCurve.exists_isFunctionField_tensor {K E : Type} [Field K] [Field E]
    [Algebra K E] (X : SmoothProjCurve K) (η : SAV.spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (k : Type) [Field k] [Algebra K k] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra (k ⊗[K] E) M)
      (_ : IsScalarTower k (k ⊗[K] E) M) (_ : IsFractionRing (k ⊗[K] E) M),
      TauCeti.IsFunctionField k M := by
  have := X.isDomain_tensor η hflat hmono k
  exact ⟨FractionRing (k ⊗[K] E), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, X.isFunctionField_tensor η hflat hmono k _⟩

end SectionConjecture
