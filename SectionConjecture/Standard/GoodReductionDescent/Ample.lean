import SectionConjecture.AbelianVarieties.Cube.Parallelogram
import SectionConjecture.Standard.GoodReductionDescent.Model
import SectionConjecture.Standard.GoodReductionDescent.SpecialFibre
import SectionConjecture.Standard.GoodReductionDescent.Translate
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Ample line bundles on an abelian scheme over a strictly henselian discrete valuation ring

* `isAmple_of_section`: let `𝒵` be an abelian scheme over a strictly henselian discrete valuation
  ring. A line bundle `M` on `𝒵` with a section whose nonvanishing locus is affine and meets the
  special fibre is ample.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianScheme.HomExtensionLocalRings

namespace SectionConjecture.Standard.GoodReductionDescent

section Field

variable {T : Type} [Field T]

open AV.AbVarProd in
/-- **Theorem of the square.** Let `t = x ≫ y` be a constant endomorphism of an abelian variety
`B`. Then `(1 + t)^* N ⊗ (1 - t)^* N ≅ N ⊗ N`. -/
theorem isomorphic_translate (B : SAV.AbVar T) (N : B.sch.left.Line) {K : Over (Spec (.of T))}
    [Unique K.left] (x : B.sch ⟶ K) (y : K ⟶ B.sch) :
    ((𝟙 B.sch * (x ≫ y) : B.sch ⟶ B.sch).left.lineMap N *
        (𝟙 B.sch * (x ≫ y)⁻¹ : B.sch ⟶ B.sch).left.lineMap N).Isomorphic (N * N) := by
  let c := B.sch.left.pic N
  let δ : B.sch ⟶ (prod B).sch := lift (𝟙 B.sch) (x ≫ y)
  have h := (Scheme.pic_eq _).mpr (AV.Parallelogram.pullback_add_sub B N)
  simp only [Scheme.pic_mul, ← Scheme.Hom.picMap_pic] at h
  have h1 := congrArg δ.left.picMap h
  simp only [map_add, Scheme.Hom.picMap_picMap, ← Over.comp_left] at h1
  have e1 : δ ≫ (p₁ : (prod B).sch ⟶ B.sch) = 𝟙 B.sch := lift_fst _ _
  have e2 : δ ≫ (p₂ : (prod B).sch ⟶ B.sch) = x ≫ y := lift_snd _ _
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, e1, e2] at h1
  have hc (y' : K ⟶ B.sch) : (x ≫ y').left.picMap (B.sch.left.pic N) = 0 := by
    have := K.left.pic_subsingleton
    rw [Over.comp_left, ← Scheme.Hom.picMap_picMap,
      Subsingleton.elim (y'.left.picMap (B.sch.left.pic N)) 0, map_zero]
  have hc' : (x ≫ y)⁻¹.left.picMap (B.sch.left.pic N) = 0 := by
    rw [← GrpObj.comp_inv]
    exact hc _
  rw [hc, hc', add_zero, add_zero] at h1
  refine (Scheme.pic_eq _).mp ?_
  simp only [Scheme.pic_mul, ← Scheme.Hom.picMap_pic]
  refine h1.trans ?_
  rw [Over.id_left, Scheme.Hom.id_picMap]
  rfl

end Field

variable {T : Type} [Field T] {O : ValuationSubring T} [IsDiscreteValuationRing O]
  {B : SAV.AbVar T} (𝒵 : B.GoodModel O)

/-- The inclusion of the generic fibre `B` in its good model. -/
abbrev genericInclusion : B.sch.left ⟶ 𝒵.sch.left :=
  𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O T)))

theorem isOpenImmersion_specMap :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O T))) :=
  LocalRings.fraction_inclusion_isOpenImmersion

instance : IsOpenImmersion (genericInclusion 𝒵) := by
  have := isOpenImmersion_specMap (O := O)
  have : IsIso 𝒵.generic.inv.left := (Over.forget _).map_isIso 𝒵.generic.inv
  infer_instance

theorem mem_range_specMap (x : Spec (.of O)) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap O T))) ↔ x ≠ closedPoint O := by
  have := isOpenImmersion_specMap (O := O)
  refine (mem_opensRange_spec x).trans ⟨fun h h' ↦ ?_, fun h ↦ ?_⟩
  · rw [h'] at h
    exact IsDiscreteValuationRing.not_a_field O h
  · by_contra h0
    exact h (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal h0)))

theorem mem_range_genericInclusion (x : 𝒵.sch.left) :
    x ∈ Set.range (genericInclusion 𝒵) ↔ 𝒵.sch.hom x ≠ closedPoint O := by
  rw [← mem_range_specMap]
  have : IsIso 𝒵.generic.inv.left := (Over.forget _).map_isIso 𝒵.generic.inv
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(pullback.snd 𝒵.sch.hom _) (𝒵.generic.inv.left y), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback 𝒵.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O T)))) x y
      hy.symm
    obtain ⟨z', rfl⟩ := 𝒵.generic.inv.left.surjective z
    exact ⟨z', hz⟩

include 𝒵 in
theorem isNoetherian_model : AlgebraicGeometry.IsNoetherian 𝒵.sch.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian 𝒵.sch.hom
  have : CompactSpace 𝒵.sch.left := QuasiCompact.compactSpace_of_compactSpace 𝒵.sch.hom
  exact {}

omit [IsDiscreteValuationRing O] in
theorem isSeparated_model : 𝒵.sch.left.IsSeparated :=
  ⟨by
    rw [← terminal.comp_from 𝒵.sch.hom]
    infer_instance⟩

theorem isIntegral_model : IsIntegral 𝒵.sch.left := by
  have : ConnectedSpace 𝒵.sch.left :=
    GeometricallyConnected.connectedSpace 𝒵.sch.hom 𝒵.sch.hom.isOpenMap
  exact isIntegral_of_smooth_dvr 𝒵.sch.hom

omit [IsDiscreteValuationRing O] in
/-- Translations of the model restrict to translations of the generic fibre by constant
endomorphisms. -/
theorem exists_translate_generic (a : 𝟙_ (Over (Spec (.of O))) ⟶ 𝒵.sch) :
    ∃ (K : Over (Spec (.of T))) (_ : Unique K.left) (x : B.sch ⟶ K) (y : K ⟶ B.sch),
      genericInclusion 𝒵 ≫ (translate a).left =
        (𝟙 B.sch * (x ≫ y)).left ≫ genericInclusion 𝒵 ∧
      genericInclusion 𝒵 ≫ (translate a⁻¹).left =
        (𝟙 B.sch * (x ≫ y)⁻¹).left ≫ genericInclusion 𝒵 := by
  let F := genericFibre O
  let K := F.obj (𝟙_ (Over (Spec (.of O))))
  let x : B.sch ⟶ K := 𝒵.generic.inv ≫ F.map (toUnit 𝒵.sch)
  have := 𝒵.isMonHom_generic
  have key (b : 𝟙_ (Over (Spec (.of O))) ⟶ 𝒵.sch) :
      genericInclusion 𝒵 ≫ (translate b).left =
        (𝟙 B.sch * (x ≫ F.map b ≫ 𝒵.generic.hom)).left ≫ genericInclusion 𝒵 := by
    have h1 : 𝒵.generic.inv ≫ F.map (translate b) =
        (𝟙 B.sch * (x ≫ F.map b ≫ 𝒵.generic.hom)) ≫ 𝒵.generic.inv := by
      rw [← cancel_mono 𝒵.generic.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, translate_eq, Functor.map_mul, F.map_id, F.map_comp, MonObj.mul_comp,
        MonObj.comp_mul]
      have h0 : 𝒵.generic.inv ≫ 𝟙 (F.obj 𝒵.sch) ≫ 𝒵.generic.hom = 𝟙 B.sch := by
        rw [Category.id_comp, Iso.inv_hom_id]
      rw [h0]
      simp only [x, Category.assoc]
    have h2 : (F.map (translate b)).left ≫ pullback.fst 𝒵.sch.hom _ =
      pullback.fst 𝒵.sch.hom _ ≫ (translate b).left := pullback.lift_fst _ _ _
    rw [Category.assoc, ← h2]
    have h3 := congrArg Over.Hom.left h1
    rw [Over.comp_left, Over.comp_left] at h3
    rw [reassoc_of% h3]
  have hinv : x ≫ F.map a⁻¹ ≫ 𝒵.generic.hom = (x ≫ F.map a ≫ 𝒵.generic.hom)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← MonObj.comp_mul, ← MonObj.mul_comp, ← Functor.map_mul, inv_mul_cancel, Functor.map_one,
      MonObj.one_comp, MonObj.comp_one]
  have hK : Nonempty (Unique K.left) := by
    have hiso : IsIso (pullback.snd (𝟙_ (Over (Spec (.of O)))).hom
        (Spec.map (CommRingCat.ofHom (algebraMap O T)))) := by
      have : IsIso (𝟙_ (Over (Spec (.of O)))).hom := inferInstanceAs (IsIso (𝟙 _))
      infer_instance
    let e := (asIso (pullback.snd (𝟙_ (Over (Spec (.of O)))).hom
        (Spec.map (CommRingCat.ofHom (algebraMap O T))))).schemeIsoToHomeo
    let u : Unique (Spec (.of T)) := inferInstanceAs (Unique (PrimeSpectrum T))
    exact ⟨e.toEquiv.unique⟩
  refine ⟨K, hK.some, x, F.map a ≫ 𝒵.generic.hom, key a, ?_⟩
  rw [key a⁻¹, hinv]

omit [IsDiscreteValuationRing O] in
theorem isIso_translate (a : 𝟙_ (Over (Spec (.of O))) ⟶ 𝒵.sch) : IsIso (translate a).left := by
  have h (b c : 𝟙_ (Over (Spec (.of O))) ⟶ 𝒵.sch) (hbc : b * c = 1) :
      translate b ≫ translate c = 𝟙 _ := by
    rw [translate_eq c, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (translate b ≫ toUnit _) (toUnit _), translate_eq, mul_assoc,
      ← MonObj.comp_mul, hbc, MonObj.comp_one, mul_one]
  exact ⟨(translate a⁻¹).left, congrArg Over.Hom.left (h a a⁻¹ (mul_inv_cancel a)),
    congrArg Over.Hom.left (h a⁻¹ a (inv_mul_cancel a))⟩

/-- **An affine section criterion for ampleness.** Let `𝒵` be an abelian scheme over a strictly
henselian discrete valuation ring. A line bundle `M` on `𝒵` with a section whose nonvanishing locus
is affine and meets the special fibre is ample. For each point `z` of the special fibre there is a
section `a` of `𝒵` such that `s` does not vanish at `z + a` and `z - a`, and by the theorem of the
square `t_a^* s ⊗ t_{-a}^* s` is, up to torsion, a section of `M ⊗ M`. -/
theorem isAmple_of_section [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)]
    {M : 𝒵.sch.left.Line} {s : 𝒵.sch.left.Raw} (hs : M.Reg s)
    (haff : IsAffineOpen (𝒵.sch.left.unitOpen s)) {u : 𝒵.sch.left}
    (hu : u ∈ 𝒵.sch.left.unitOpen s) (hu0 : 𝒵.sch.hom u = closedPoint O) : M.IsAmple := by
  let f := 𝒵.sch.hom
  have := isNoetherian_model 𝒵
  have := isIntegral_model 𝒵
  have := isSeparated_model 𝒵
  refine ⟨inferInstance, fun z ↦ ?_⟩
  -- it is enough to treat the points of the special fibre
  obtain ⟨z₀, hz₀, hzz⟩ : ∃ z₀, f z₀ = closedPoint O ∧ z ⤳ z₀ := by
    have h1 : IsClosed (f '' closure {z}) := f.isClosedMap _ isClosed_closure
    obtain ⟨z₀, h2, h3⟩ : closedPoint O ∈ f '' closure {z} :=
      (IsLocalRing.specializes_closedPoint (f z)).mem_closed h1 ⟨z, subset_closure rfl, rfl⟩
    exact ⟨z₀, h3, specializes_iff_mem_closure.mpr h2⟩
  obtain ⟨a, ha₁, ha₂⟩ := exists_translate_mem (𝒵.sch.left.unitOpen s) hu hu0 hz₀
  let τ₁ := (translate a).left
  let τ₂ := (translate a⁻¹).left
  let N := τ₁.lineMap M * τ₂.lineMap M
  let v := τ₁.rawMap s * τ₂.rawMap s
  have hv : N.Reg v := (hs.pull τ₁).mul (hs.pull τ₂)
  have hvu : 𝒵.sch.left.unitOpen v =
      τ₁ ⁻¹ᵁ 𝒵.sch.left.unitOpen s ⊓ τ₂ ⁻¹ᵁ 𝒵.sch.left.unitOpen s := by
    rw [Scheme.unitOpen_mul, hs.preimage_unitOpen, hs.preimage_unitOpen]
  have : IsIso τ₁ := isIso_translate 𝒵 a
  have : IsIso τ₂ := isIso_translate 𝒵 a⁻¹
  have hvaff : IsAffineOpen (𝒵.sch.left.unitOpen v) := by
    rw [hvu]
    exact (haff.preimage τ₁).inf (haff.preimage τ₂)
  -- by the theorem of the square, `N` and `M ⊗ M` agree on the generic fibre
  let w := genericInclusion 𝒵
  obtain ⟨K, _, x, y, h₁, h₂⟩ := exists_translate_generic 𝒵 a
  have hP : (w.lineMap (N / (M * M))).Isomorphic 1 := by
    have h3 := isomorphic_translate B (w.lineMap M) x y
    rw [← Scheme.pic_eq] at h3 ⊢
    simp only [Scheme.pic_mul, Scheme.pic_div, Scheme.pic_one, map_mul, map_div, N,
      ← Scheme.Hom.picMap_pic, Scheme.Hom.picMap_picMap] at h3 ⊢
    rw [h₁, h₂, h3, sub_self]
  obtain ⟨d, hd, hPd⟩ := exists_pow_isomorphic_one f w (mem_range_genericInclusion 𝒵) hP
  have hN : (N ^ d).Isomorphic (M ^ (2 * d)) := by
    rw [← Scheme.pic_eq] at hPd ⊢
    simp only [Scheme.pic_mul, Scheme.pic_div, Scheme.pic_one, Scheme.pic_pow, smul_sub] at hPd ⊢
    rw [sub_eq_zero.mp hPd, mul_comm, mul_smul, two_smul]
  obtain ⟨u', hu'⟩ := LineBundle.isomorphic_iff.mp hN
  refine ⟨2 * d, by omega, u'.val * v ^ d, ?_, ?_, ?_⟩
  · rw [← hu']
    exact LineBundle.reg_principalLine_mul.mpr fun x ↦ (hv x).pow d
  · refine (Pi.isUnit_iff.mp u'.isUnit z).mul (IsUnit.pow d ?_)
    refine Scheme.isUnit_of_mem_unitOpen (hzz.mem_open (𝒵.sch.left.unitOpen v).isOpen ?_)
    rw [hvu]
    exact ⟨ha₁, ha₂⟩
  · rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq, Scheme.unitOpen_pow _ v hd.ne']
    exact hvaff

end SectionConjecture.Standard.GoodReductionDescent
