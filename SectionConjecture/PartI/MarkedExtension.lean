import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.PointField
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.PartI.ChartDerivation

/-!
# Restricting the marked factors to the field of definition

In the proof of Lemma 8.2 (`lem:graph`) of the draft, a coordinate of the product
is a conjugate of the original curve. Work over the common Galois field of
definition and construct a comparison with the original field. Use the same
map on algebraic closures to compare the geometric function fields and the
sections. The representatives still multiply modulo the closed geometric
commutator after restriction.
-/

noncomputable section

open scoped TensorProduct

namespace SectionConjecture.PartI

variable {K F L E : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  [Field L] [CharZero L] [Field E] [Algebra L E]

/-- Lift a continuous representative through an injective arithmetic fundamental
group comparison that identifies the geometric groups. Its multiplicative defect
remains in the closed geometric commutator. This is the restriction of the
abelian section to the coefficient field in draft §8, `lem:graph`. -/
theorem exists_abelian_section_lift
    (γ : GK L E →* GK K F) (hγi : Function.Injective γ) (hγc : Continuous γ)
    (ι : Pi1 L E →ₜ* Pi1 K F) (hιi : Function.Injective ι)
    (hcomm : ∀ x, pi1Res K F (ι x) = γ (pi1Res L E x))
    (hgeom : (pi1Res L E).ker.map ι.toMonoidHom = (pi1Res K F).ker)
    (hrange : ι.toMonoidHom.range = γ.range.comap (pi1Res K F))
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ fL : GK L E → Pi1 L E, Continuous fL ∧ (∀ g, pi1Res L E (fL g) = g) ∧
      (∀ g h, fL (g * h) * (fL g * fL h)⁻¹ ∈
        (⁅(pi1Res L E).ker, (pi1Res L E).ker⁆ : Subgroup (Pi1 L E)).topologicalClosure) ∧
      ∀ g, ι (fL g) = f (γ g) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  have hpre (g : GK L E) : ∃ t : Pi1 L E, ι t = f (γ g) := by
    change f (γ g) ∈ ι.toMonoidHom.range
    rw [hrange, Subgroup.mem_comap, hres]
    exact ⟨g, rfl⟩
  choose fL hfL using hpre
  have hιe := (ι.continuous.isClosedEmbedding hιi).isEmbedding
  have hc : Continuous fL := by
    apply hιe.continuous_iff.mpr
    change Continuous (ι ∘ fL)
    rw [show (ι ∘ fL) = f ∘ γ from funext hfL]
    exact hcont.comp hγc
  have hr (g : GK L E) : pi1Res L E (fL g) = g := by
    apply hγi
    rw [← hcomm, hfL, hres]
  let Δ := (pi1Res L E).ker
  let N : Subgroup (Pi1 L E) := ⁅Δ, Δ⁆
  have hmap : N.map ι.toMonoidHom = ⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ := by
    rw [show N = ⁅Δ, Δ⁆ from rfl, Subgroup.map_commutator, hgeom]
  refine ⟨fL, hc, hr, fun g h ↦ ?_, hfL⟩
  let x := fL (g * h) * (fL g * fL h)⁻¹
  have hx : ι x ∈ closure (ι '' (N : Set (Pi1 L E))) := by
    change ι x ∈ (N.map ι.toMonoidHom).topologicalClosure
    rw [hmap]
    simpa only [x, map_mul, map_inv, hfL] using hab (γ g) (γ h)
  obtain ⟨y, hy, hxy⟩ := ι.continuous.isClosedMap.closure_image_subset
    (N : Set (Pi1 L E)) hx
  change x ∈ N.topologicalClosure
  exact hιi hxy ▸ hy


omit [CharZero L] in
/-- The extension of constants inside the fixed algebraic closure, with both
closures compared by the same embedding. The field is the compositum of
the original function field and the embedded coefficient field of draft §8. -/
theorem exists_marked_extension_fields (hF : IsCurveFunctionField K F)
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a) :
    ∃ (E' : Type) (_ : Field E') (_ : Algebra L E'), IsCurveFunctionField L E' ∧ genus L E' = genus K F ∧
      ∃ (e : Ω F ≃+* Ω E') (w : Kbar K F ≃+* Kbar L E'),
        (∀ a : Kbar K F, e a = (w a : Ω E')) ∧
        (∀ a : L, w (i a) = algebraMap L (Kbar L E') a) ∧
        (algebraMap E' (Ω E')).fieldRange = (algebraMap L (Ω E')).fieldRange ⊔
          (algebraMap F (Ω F)).fieldRange.map e.toRingHom := by
  let iΩ := (Kbar K F).val.toRingHom.comp i
  let : Algebra K L := jK.toAlgebra
  let : Algebra L (Kbar K F) := i.toAlgebra
  let : Algebra L (Ω F) := iΩ.toAlgebra
  have : IsScalarTower K L (Kbar K F) := .of_algebraMap_eq fun a ↦ (hi a).symm
  have : IsScalarTower K L (Ω F) := .of_algebraMap_eq fun a ↦
    congrArg Subtype.val (hi a).symm
  have : IsScalarTower L (Kbar K F) (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic K L := ⟨fun a ↦
    (isAlgebraic_algebraMap_iff i.injective).mp (Algebra.IsAlgebraic.isAlgebraic (i a))⟩
  have : Algebra.IsAlgebraic L (Kbar K F) := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let f := IsScalarTower.toAlgHom K F (Ω F)
  let B := IntermediateField.adjoin L (Set.range f)
  have hB := isCurve_adjoin_of_algebraic_constants (C := L) hF f
  have : IsScalarTower K L B := .of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K L (Ω F) a)
  let fB : F →ₐ[K] B := f.codRestrict (B.toSubalgebra.restrictScalars K) fun a ↦
    IntermediateField.subset_adjoin L (Set.range f) ⟨a, rfl⟩
  let μ : L ⊗[K] F →ₐ[L] B :=
    Algebra.TensorProduct.lift (Algebra.ofId L B) fB (fun _ _ ↦ mul_comm _ _)
  have hμ (a : F) : μ ((1 : L) ⊗ₜ[K] a) = fB a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  let : Algebra (L ⊗[K] F) B := μ.toAlgebra
  have : IsScalarTower L (L ⊗[K] F) B := .of_algebraMap_eq fun _ ↦ (μ.commutes _).symm
  have : IsFractionRing (L ⊗[K] F) B := ConstantExtension.isFractionRing_tensor_of_adjoin
    hF f B rfl μ (fun a ↦ congrArg Subtype.val (hμ a))
  have hgB : genus L B = genus K F := ConstantExtension.genus_eq hF hB
  let : Algebra F B := (f.toRingHom.codRestrict B.toSubfield fun a ↦
    IntermediateField.subset_adjoin L (Set.range f) ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower F B (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree B (Ω F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr B.val.injective
  have : IsAlgClosure B (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) B⟩
  let e := IsAlgClosure.equiv B (Ω F) (Ω B)
  let fL := (e.restrictScalars L).toAlgHom.comp (IsScalarTower.toAlgHom L (Kbar K F) (Ω F))
  have hmem (a : Kbar K F) : fL a ∈ Kbar L B :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic a).algHom fL)
  let u := fL.codRestrict (Kbar L B).toSubalgebra hmem
  have : Module.IsTorsionFree L (Kbar L B) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap L (Kbar L B)).injective
  have hu : Function.Bijective u :=
    (Algebra.IsAlgebraic.algHom_bijective₂ u (IsAlgClosed.lift : Kbar L B →ₐ[L] Kbar K F)).1
  let w := AlgEquiv.ofBijective u hu
  refine ⟨B, inferInstance, inferInstance, hB, hgB, e.toRingEquiv, w.toRingEquiv,
    fun _ ↦ rfl, fun a ↦ w.commutes a, ?_⟩
  have hb : B.toSubfield = iΩ.fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
    change (IntermediateField.adjoin L (Set.range (algebraMap F (Ω F)))).toSubfield = _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
    change Subfield.closure (Set.range iΩ) ⊔ Subfield.closure (Set.range (algebraMap F (Ω F))) = _
    rw [← RingHom.coe_fieldRange, ← RingHom.coe_fieldRange, Subfield.closure_eq, Subfield.closure_eq]
  have hBe : B.toSubfield.map e.toRingHom = (algebraMap B (Ω B)).fieldRange := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, (e.commutes ⟨a, ha⟩).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.property, e.commutes a⟩
  have hLe : iΩ.fieldRange.map e.toRingHom = (algebraMap L (Ω B)).fieldRange := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, ((e.restrictScalars L).commutes a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨iΩ a, ⟨a, rfl⟩, (e.restrictScalars L).commutes a⟩
  change _ = _ ⊔ (algebraMap F (Ω F)).fieldRange.map e.toRingHom
  rw [← hBe, hb, Subfield.map_sup, hLe]


/-- The arithmetic and geometric comparisons over the common coefficient
field in draft §8, `lem:graph`. A single identification of the ambient algebraic
closures determines both restriction maps. -/
structure MarkedConstantExtension (i : L →+* Kbar K F) where
  /-- The function field after adjoining the coefficients. -/
  fieldType : Type
  /-- Field structure of the compositum. -/
  [field : Field fieldType]
  /-- The new field of constants. -/
  [algebra : Algebra L fieldType]
  /-- The base-changed function field is a curve function field over `L`. -/
  curve : IsCurveFunctionField L fieldType
  /-- Extension of the constants preserves the genus. -/
  genus_eq : genus L fieldType = genus K F
  /-- The fixed comparison on the ambient algebraic closures. -/
  e : Ω F ≃+* Ω fieldType
  /-- The resulting comparison on the algebraic constants. -/
  w : Kbar K F ≃+* Kbar L fieldType
  /-- The comparison on constants is the restriction of `e`. -/
  e_constants : ∀ a : Kbar K F, e a = (w a : Ω fieldType)
  /-- The comparison identifies the embedded coefficients with the base field. -/
  w_base : ∀ a : L, w (i a) = algebraMap L (Kbar L fieldType) a
  /-- The function field is the compositum of the old function field and the coefficients. -/
  compositum : (algebraMap fieldType (Ω fieldType)).fieldRange =
    (algebraMap L (Ω fieldType)).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange.map e.toRingHom
  /-- Restriction on absolute Galois groups of the constants. -/
  γ : GK L fieldType →* GK K F
  /-- Restriction on the constants is injective. -/
  γ_injective : Function.Injective γ
  /-- Restriction on the constants is continuous. -/
  γ_continuous : Continuous γ
  /-- The constants comparison intertwines the absolute Galois actions. -/
  γ_apply : ∀ g a, w (γ g a) = g (w a)
  /-- The image consists of automorphisms fixing the embedded coefficient field. -/
  γ_mem_range : ∀ g, g ∈ γ.range ↔ ∀ a : L, g (i a) = i a
  /-- Restriction on automorphisms of the ambient algebraic closures. -/
  j : Gal(Ω fieldType / fieldType) →* Gal(Ω F / F)
  /-- The restriction on the ambient algebraic closures is continuous. -/
  j_continuous : Continuous j
  /-- The ambient comparison intertwines the absolute Galois actions. -/
  j_apply : ∀ σ x, e (j σ x) = σ (e x)
  /-- The ambient image contains exactly the automorphisms fixing the coefficients. -/
  j_range : j.range = γ.range.comap (res K F)
  /-- Arithmetic fundamental group comparison. -/
  ι : Pi1 L fieldType →ₜ* Pi1 K F
  /-- The comparison is injective. -/
  ι_injective : Function.Injective ι
  /-- The comparison respects the maps to the constants. -/
  ι_commutes : ∀ x, pi1Res K F (ι x) = γ (pi1Res L fieldType x)
  /-- The geometric group is unchanged under extension of constants. -/
  ι_geometric : (pi1Res L fieldType).ker.map ι.toMonoidHom = (pi1Res K F).ker
  /-- The arithmetic image is the inverse image of the new constants group. -/
  ι_range : ι.toMonoidHom.range = γ.range.comap (pi1Res K F)
  /-- The arithmetic comparison is induced by ambient Galois restriction. -/
  ι_apply : ∀ σ, (j σ : Pi1 K F) = ι (σ : Pi1 L fieldType)

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

omit [CharZero K] [CharZero L] in
/-- An automorphism over the compositum is determined by its restriction. -/
theorem MarkedConstantExtension.j_injective {i : L →+* Kbar K F}
    (B : MarkedConstantExtension i) : Function.Injective B.j := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := B.e.surjective x
  rw [← B.j_apply, h, B.j_apply]

end SectionConjecture.PartI

namespace SectionConjecture.PartI

variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L]

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

/-- Under the inverse ambient comparison the new function field is the
compositum of the embedded coefficient field and the old function field. -/
theorem MarkedConstantExtension.base_range {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j) :
    (algebraMap B.fieldType (Ω B.fieldType)).fieldRange.map B.e.symm.toRingHom =
      ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
  have hc : B.e.symm.toRingHom.comp (algebraMap L (Ω B.fieldType)) =
      (Kbar K F).val.toRingHom.comp j := by
    ext a
    change B.e.symm (algebraMap L (Ω B.fieldType) a) = (j a : Ω F)
    apply B.e.injective
    exact (B.e.apply_symm_apply _).trans
      ((B.e_constants (j a)).trans (congrArg Subtype.val (B.w_base a))).symm
  rw [B.compositum, Subfield.map_sup, Subfield.map_map, RingEquiv.symm_toRingHom_comp_toRingHom]
  simp only [RingHom.map_fieldRange, RingHom.id_comp, hc]

/-- Extending the coefficients within the algebraic constants leaves the
geometric function field unchanged under the ambient comparison. -/
theorem MarkedConstantExtension.geomField_map_symm {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j) :
    (geomField L B.fieldType).map B.e.symm.toRingHom = geomField K F := by
  have hc : (Kbar L B.fieldType).toSubfield.map B.e.symm.toRingHom = (Kbar K F).toSubfield := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := B.w.surjective (⟨y, hy⟩ : Kbar L B.fieldType)
      have he : B.e (a : Ω F) = y := (B.e_constants a).trans (congrArg Subtype.val ha)
      change B.e.symm y ∈ (Kbar K F).toSubfield
      rw [← he, B.e.symm_apply_apply]
      exact a.property
    · intro hx
      let a : Kbar K F := ⟨x, hx⟩
      refine ⟨B.w a, (B.w a).property, ?_⟩
      change B.e.symm (B.w a : Ω B.fieldType) = (a : Ω F)
      rw [← B.e_constants a, B.e.symm_apply_apply]
  have hL : ((Kbar K F).val.toRingHom.comp j).fieldRange ≤ (Kbar K F).toSubfield := by
    rintro _ ⟨a, rfl⟩
    exact (j a).property
  change ((Kbar L B.fieldType).toSubfield ⊔ (algebraMap B.fieldType (Ω B.fieldType)).fieldRange).map
    B.e.symm.toRingHom = (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  rw [Subfield.map_sup, hc, B.base_range, ← sup_assoc, sup_eq_left.mpr hL]

section Twist

variable [NumberField K] [NumberField L]

/-- Restrict an automorphism of the algebraic constants to the chosen finite
Galois field of definition. -/
theorem exists_markedBase_const_aut [IsGalois ℚ L]
    (i : L →+* Kbar K F) (τ : RingAut (Kbar K F)) :
    ∃ γ : L ≃ₐ[ℚ] L, ∀ a, i (γ a) = τ (i a) := by
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Algebra L (Kbar K F) := i.toAlgebra
  have : IsScalarTower ℚ L (Kbar K F) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let γ := τ.toRatAlgEquiv.restrictNormal L
  exact ⟨γ, fun a ↦ AlgEquiv.restrictNormal_commutes τ.toRatAlgEquiv L a⟩

/-- Twisting a finite Galois field of definition preserves its ambient image. -/
theorem markedBase_range_eq_of_twist [IsGalois ℚ L]
    (i : L →+* Kbar K F) (τ : RingAut (Kbar K F)) :
    ((Kbar K F).val.toRingHom.comp (τ.symm.toRingHom.comp i)).fieldRange =
      ((Kbar K F).val.toRingHom.comp i).fieldRange := by
  obtain ⟨γ, hγ⟩ := exists_markedBase_const_aut i τ.symm
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨γ a, congrArg (fun y : Kbar K F ↦ (y : Ω F)) (hγ a)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := γ.surjective a
    exact ⟨b, congrArg (fun y : Kbar K F ↦ (y : Ω F)) ((hγ b).symm.trans (congrArg i hb))⟩

/-- Rationality over the finite Galois field of definition is unchanged
by the twist of the constants. -/
theorem pointDefinedOver_twist [IsGalois ℚ L]
    (i : L →+* Kbar K F) (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
    (hW : PointDefinedOver W i) :
    PointDefinedOver W (τ.symm.toRingHom.comp i) := by
  unfold PointDefinedOver at *
  rwa [markedBase_range_eq_of_twist i τ]

/-- The conjugate embedding extends the original constants through an
appropriately twisted embedding of `K` into the same `L`. -/
theorem exists_markedBase_conjugate_constants [IsGalois ℚ L]
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a, i (jK a) = algebraMap K (Kbar K F) a)
    (τ : RingAut (Kbar K F)) :
    ∃ u : K →+* L, ∀ a, (τ.symm.toRingHom.comp i) (u a) = algebraMap K (Kbar K F) a := by
  obtain ⟨γ, hγ⟩ := exists_markedBase_const_aut i τ
  refine ⟨γ.toRingHom.comp jK, fun a ↦ ?_⟩
  change τ.symm (i (γ (jK a))) = _
  rw [hγ, RingEquiv.symm_apply_apply, hi]

end Twist

end SectionConjecture.PartI
