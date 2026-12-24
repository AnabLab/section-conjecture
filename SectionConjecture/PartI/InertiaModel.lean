import SectionConjecture.Standard.GeometricBase
import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import SectionConjecture.PartI.DiagonalCentre
import SectionConjecture.PartI.SpecialFibreStalk

/-!
# The generic point of the special fibre over the algebraic constants

For specialization in draft §5, `splitglobal.tex` l.103–108, base change the good model
to the valuation ring in the algebraic closure of the constant field. Identify its generic
point using the compositum and obtain the valuation given by the generic special-fibre stalk.
The projections of the pullback describe the action of automorphisms of the constants.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- An endomorphism of the fraction field compatible with a scheme endomorphism
that fixes the residue point restricts to the valuation ring and fixes its residue
field, provided the valuation ring is the stalk at that point. -/
theorem exists_restrict_of_fixed_specialization {E : Type} [Field E]
    (V : ValuationSubring E) {Y : Scheme.{0}} (φ : Spec (.of V) ⟶ Y)
    [IsIso (φ.stalkMap (IsLocalRing.closedPoint V))] (g : Y ⟶ Y) (τ : E →+* E)
    (hgen : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ =
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ ≫ g)
    (hres : Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫ φ ≫ g =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫ φ) :
    ∃ t : V →+* V, (algebraMap V E).comp t = τ.comp (algebraMap V E) ∧
      (IsLocalRing.residue V).comp t = IsLocalRing.residue V := by
  let c := IsLocalRing.closedPoint V
  let y := φ c
  let κ := IsLocalRing.ResidueField V
  let b := CommRingCat.ofHom (IsLocalRing.residue V)
  let a := CommRingCat.ofHom (algebraMap V E)
  have hc : Spec.map b (IsLocalRing.closedPoint κ) = c :=
    IsLocalRing.PrimeSpectrum.comap_residue V _
  have hclosed : (φ ≫ g) c = y := by
    have h := congrArg (fun h : Spec (.of κ) ⟶ Y ↦ h (IsLocalRing.closedPoint κ)) hres
    change g (φ (Spec.map b (IsLocalRing.closedPoint κ))) =
      φ (Spec.map b (IsLocalRing.closedPoint κ)) at h
    rw [hc] at h
    exact h
  let r : Y.presheaf.stalk y ⟶ .of V := Scheme.stalkClosedPointTo φ
  have : IsIso r := by
    dsimp only [r, Scheme.stalkClosedPointTo]
    infer_instance
  have hr : Spec.map r ≫ Y.fromSpecStalk y = φ :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk φ
  have : Mono φ := by
    rw [← hr]
    infer_instance
  let q : Y.presheaf.stalk y ⟶ .of V :=
    Y.presheaf.stalkSpecializes (specializes_of_eq hclosed) ≫ Scheme.stalkClosedPointTo (φ ≫ g)
  have hq : Spec.map q ≫ Y.fromSpecStalk y = φ ≫ g := by
    dsimp only [q]
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  let t : CommRingCat.of V ⟶ CommRingCat.of V := inv r ≫ q
  have hrt : r ≫ t = q := by
    dsimp only [t]
    rw [IsIso.hom_inv_id_assoc]
  have ht : Spec.map t ≫ φ = φ ≫ g := by
    calc
      Spec.map t ≫ φ = Spec.map (r ≫ t) ≫ Y.fromSpecStalk y := by
        rw [Spec.map_comp r t, Category.assoc, hr]
      _ = φ ≫ g := by rw [hrt, hq]
  have hgen' : Spec.map a ≫ Spec.map t = Spec.map (CommRingCat.ofHom τ) ≫ Spec.map a := by
    apply (cancel_mono φ).mp
    rw [Category.assoc, Category.assoc, ht]
    exact hgen.symm
  have hres' : Spec.map b ≫ Spec.map t = Spec.map b := by
    apply (cancel_mono φ).mp
    rw [Category.assoc, ht]
    exact hres
  have h₁ : t ≫ a = a ≫ CommRingCat.ofHom τ := Spec.map_injective
    ((Spec.map_comp t a).trans (hgen'.trans (Spec.map_comp a _).symm))
  have h₂ : t ≫ b = b := Spec.map_injective ((Spec.map_comp t b).trans hres')
  exact ⟨t.hom, congrArg CommRingCat.Hom.hom h₁, congrArg CommRingCat.Hom.hom h₂⟩

end SectionConjecture.Standard

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard

open scoped GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F] {X : SmoothProjCurve K}
  (W : ValuationSubring (Kbar K F)) (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F))))

local notation "C" => Kbar K F
local notation "E" => GeometricTower.base K F
local notation "O" => W.comap (algebraMap K (Kbar K F))

/-- The extension of valuation rings used to base change the good model. -/
abbrev inertiaModelRingMap : O →+* W := integralMap (W := W) rfl

/-- The good model after extending its base valuation ring to the geometric constants. -/
abbrev inertiaModel : Over (Spec (.of W)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (inertiaModelRingMap W)))).obj 𝒳.sch

/-- The geometric constant valuation ring embeds into the compositum. -/
abbrev inertiaModelGenericRingMap : W →+* E :=
  (algebraMap C E).comp W.subtype

private def originalGenericPoint (η : SAV.spec K F ⟶ X.toOver) :
    Spec (.of F) ⟶ 𝒳.sch.left := η.left ≫ 𝒳.generic.inv.left ≫ pullback.fst _ _

private theorem originalGenericPoint_over (η : SAV.spec K F ⟶ X.toOver) :
    originalGenericPoint W 𝒳 η ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap K F).comp (algebraMap O K))) := by
  have h₁ := Over.w 𝒳.generic.inv
  have h₂ := Over.w η
  simp only [Over.pullback_obj_hom] at h₁
  rw [originalGenericPoint, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
    𝒳.generic.inv.left, h₁, ← Category.assoc, h₂]
  simp [SAV.spec, ← Spec.map_comp]

/-- The generic point of the model over the compositum of the function field and the
algebraic constants. -/
def inertiaModelGenericPoint (η : SAV.spec K F ⟶ X.toOver) :
    Spec (.of E) ⟶ (inertiaModel W 𝒳).left :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ originalGenericPoint W 𝒳 η)
    (Spec.map (CommRingCat.ofHom (inertiaModelGenericRingMap W))) (by
      rw [Category.assoc, originalGenericPoint_over, ← Spec.map_comp, ← Spec.map_comp]
      rfl)

@[reassoc (attr := simp)]
theorem inertiaModelGenericPoint_fst (η : SAV.spec K F ⟶ X.toOver) :
    inertiaModelGenericPoint W 𝒳 η ≫ pullback.fst 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (inertiaModelRingMap W))) =
    Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ originalGenericPoint W 𝒳 η :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem inertiaModelGenericPoint_snd (η : SAV.spec K F ⟶ X.toOver) :
    inertiaModelGenericPoint W 𝒳 η ≫ (inertiaModel W 𝒳).hom =
      Spec.map (CommRingCat.ofHom (inertiaModelGenericRingMap W)) :=
  pullback.lift_snd _ _ _

/-- The endomorphism of the model induced by a compatible endomorphism of the base
valuation ring. -/
def inertiaModelMap (r : W →+* W) (hr : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W) :
    (inertiaModel W 𝒳).left ⟶ (inertiaModel W 𝒳).left :=
  pullback.lift (pullback.fst _ _) ((inertiaModel W 𝒳).hom ≫ Spec.map (CommRingCat.ofHom r)) (by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]
    exact pullback.condition)

@[reassoc (attr := simp)]
theorem inertiaModelMap_fst (r : W →+* W)
    (hr : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W) :
    inertiaModelMap W 𝒳 r hr ≫ pullback.fst 𝒳.sch.hom
      (Spec.map (CommRingCat.ofHom (inertiaModelRingMap W))) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem inertiaModelMap_snd (r : W →+* W)
    (hr : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W) :
    inertiaModelMap W 𝒳 r hr ≫ (inertiaModel W 𝒳).hom =
      (inertiaModel W 𝒳).hom ≫ Spec.map (CommRingCat.ofHom r) :=
  pullback.lift_snd _ _ _

/-- Compatibility of the generic point with the action on the extended base valuation ring. -/
theorem inertiaModelGenericPoint_comm (η : SAV.spec K F ⟶ X.toOver) (r : W →+* W)
    (hr : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W) (τ : E →+* E)
    (hτF : τ.comp (algebraMap F E) = algebraMap F E)
    (hτW : τ.comp (inertiaModelGenericRingMap W) = (inertiaModelGenericRingMap W).comp r) :
    Spec.map (CommRingCat.ofHom τ) ≫ inertiaModelGenericPoint W 𝒳 η =
      inertiaModelGenericPoint W 𝒳 η ≫ inertiaModelMap W 𝒳 r hr := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, inertiaModelMap_fst, inertiaModelGenericPoint_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hτF]
  · change (Spec.map (CommRingCat.ofHom τ) ≫ inertiaModelGenericPoint W 𝒳 η) ≫
        (inertiaModel W 𝒳).hom = _ ≫ (inertiaModel W 𝒳).hom
    rw [Category.assoc, Category.assoc, inertiaModelMap_snd, inertiaModelGenericPoint_snd,
      ← Category.assoc, inertiaModelGenericPoint_snd, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hτW]

open scoped TensorProduct
open ConstantExtension

/-- The generic morphism of the model over the compositum remains flat and monic. -/
theorem inertiaModelGenericPoint_flat_mono [CharZero K] (hF : IsCurveFunctionField K F)
    (η : SAV.spec K F ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left) :
    Flat (inertiaModelGenericPoint W 𝒳 η) ∧ Mono (inertiaModelGenericPoint W 𝒳 η) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let B : IntermediateField C (Ω F) := (GeometricTower.base K F).toSubfield.toIntermediateField
    (fun c ↦ GeometricTower.constants_mem K F c)
  let f := IsScalarTower.toAlgHom K F (Ω F)
  have he : B = IntermediateField.adjoin C (Set.range f) := by
    apply IntermediateField.toSubfield_injective
    change (GeometricTower.base K F).toSubfield = _
    have hk : Set.range (algebraMap C (Ω F)) = (C : Set (Ω F)) := by
      ext x
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [GeometricTower.base_eq_adjoin, IntermediateField.adjoin_toSubfield,
      IntermediateField.adjoin_toSubfield, hk, Set.union_comm]
    rfl
  have : IsScalarTower K C E := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (by
    change algebraMap F (Ω F) (algebraMap K F a) = algebraMap C (Ω F) (algebraMap K C a)
    rw [← IsScalarTower.algebraMap_apply K F, ← IsScalarTower.algebraMap_apply K C])
  let μ : C ⊗[K] F →ₐ[C] E := Algebra.TensorProduct.lift (Algebra.ofId C E)
    (IsScalarTower.toAlgHom K F E) (fun _ _ ↦ mul_comm _ _)
  have hμ (x : F) : μ ((1 : C) ⊗ₜ[K] x) = algebraMap F E x :=
    (Algebra.TensorProduct.lift_tmul (Algebra.ofId C E)
      (IsScalarTower.toAlgHom K F E) _ (1 : C) x).trans (by
        rw [map_one, one_mul]
        rfl)
  let : Algebra (C ⊗[K] F) E := μ.toAlgebra
  have : IsScalarTower C (C ⊗[K] F) E :=
    IsScalarTower.of_algebraMap_eq (R := C) (S := C ⊗[K] F) (A := E)
      fun c ↦ (μ.commutes c).symm
  have hfrac := isFractionRing_tensor_of_adjoin hF f B he μ
    (fun x ↦ congrArg Subtype.val (hμ x))
  have : IsFractionRing (C ⊗[K] F) E := hfrac
  let ξ := tensorGenericPoint (k := C) (L := E) η
  have : Flat ξ.left := tensorGenericPoint_flat (k := C) (L := E) η hflat
  have : Mono ξ.left := tensorGenericPoint_mono (k := C) (L := E) η hmono
  let α := Spec.map (CommRingCat.ofHom (algebraMap K C))
  let β := Spec.map (CommRingCat.ofHom (algebraMap W C))
  let γ := Spec.map (CommRingCat.ofHom (inertiaModelRingMap W))
  let δ := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let U := (Over.pullback α).obj X.toOver
  let i := 𝒳.generic.inv.left ≫ pullback.fst 𝒳.sch.hom δ
  have hi : IsPullback i X.toOver.hom 𝒳.sch.hom δ := by
    have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
    have hs : IsPullback 𝒳.generic.inv.left X.toOver.hom
        (pullback.snd 𝒳.sch.hom δ) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact Over.w 𝒳.generic.inv⟩
    simpa only [Category.id_comp] using hs.paste_horiz (IsPullback.of_hasPullback 𝒳.sch.hom δ)
  have heq : α ≫ δ = β ≫ γ :=
    (SmoothProjCurve.GoodModel.spec_map_comp_comapRingHom (algebraMap K C) rfl).symm
  have hU : IsPullback (pullback.fst X.toOver.hom α ≫ i) U.hom 𝒳.sch.hom (β ≫ γ) := by
    rw [← heq]
    exact (IsPullback.of_hasPullback X.toOver.hom α).paste_horiz hi
  let j : U.left ⟶ (inertiaModel W 𝒳).left :=
    pullback.lift (pullback.fst X.toOver.hom α ≫ i) (U.hom ≫ β) (by rw [hU.w, Category.assoc])
  have hj : IsPullback j U.hom (inertiaModel W 𝒳).hom β := by
    have e₁ : j ≫ pullback.fst 𝒳.sch.hom γ = pullback.fst X.toOver.hom α ≫ i :=
      pullback.lift_fst _ _ _
    have e₂ : j ≫ (inertiaModel W 𝒳).hom = U.hom ≫ β := pullback.lift_snd _ _ _
    exact (e₁.symm ▸ hU).of_right e₂ (IsPullback.of_hasPullback 𝒳.sch.hom γ)
  have : Module.Flat W C := IsLocalization.flat C (nonZeroDivisors W)
  have : Flat β := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Epi (CommRingCat.ofHom (algebraMap W C)) := CommRingCat.epi_iff_epi.mpr inferInstance
  have : Mono β := Functor.map_mono Scheme.Spec (CommRingCat.ofHom (algebraMap W C)).op
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) hj.flip inferInstance
  have : Mono j := hj.mono_fst_of_mono
  have hξfst : ξ.left ≫ pullback.fst X.toOver.hom α =
      Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ η.left := by
    change (Spec.map (CommRingCat.ofHom (algebraMap (C ⊗[K] F) E)) ≫ tensorToBaseChange η) ≫
      pullback.fst X.toOver.hom (SAV.spec K C).hom = _
    simp only [tensorToBaseChange, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    apply congrArg (fun z : Spec (.of E) ⟶ Spec (.of F) ↦ z ≫ η.left)
    apply congrArg Spec.map
    ext x
    exact congrArg Subtype.val (hμ x)
  have hg : inertiaModelGenericPoint W 𝒳 η = ξ.left ≫ j := by
    apply pullback.hom_ext
    · rw [inertiaModelGenericPoint_fst, Category.assoc]
      change _ = ξ.left ≫ j ≫ pullback.fst 𝒳.sch.hom γ
      rw [show j ≫ pullback.fst 𝒳.sch.hom γ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc, hξfst, Category.assoc]
      rfl
    · change inertiaModelGenericPoint W 𝒳 η ≫ (inertiaModel W 𝒳).hom =
        (ξ.left ≫ j) ≫ (inertiaModel W 𝒳).hom
      rw [inertiaModelGenericPoint_snd, Category.assoc,
        show j ≫ (inertiaModel W 𝒳).hom = _ from pullback.lift_snd _ _ _, ← Category.assoc]
      change _ = (ξ.left ≫ ((baseChangeOver K C).obj X.toOver).hom) ≫ β
      rw [Over.w ξ]
      change _ = Spec.map (CommRingCat.ofHom (algebraMap C E)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap W C))
      rw [← Spec.map_comp]
      rfl
  rw [hg]
  exact ⟨inferInstance, inferInstance⟩

open IsLocalRing in
open OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothGeometricIntegrality.Construction in
/-- The generic point of the special fibre supplies a valuation of the geometric function
field over the chosen constant valuation. -/
theorem exists_inertiaModelValuation [CharZero K] (hF : IsCurveFunctionField K F)
    (η : SAV.spec K F ⟶ X.toOver) (hflat : Flat η.left) (hmono : Mono η.left) :
    ∃ (V : ValuationSubring E) (hV : V.comap (algebraMap C E) = W)
      (φ : Spec (.of V) ⟶ (inertiaModel W 𝒳).left),
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ = inertiaModelGenericPoint W 𝒳 η ∧
      φ ≫ (inertiaModel W 𝒳).hom = Spec.map (CommRingCat.ofHom (integralMap hV)) ∧
      (∀ x : (inertiaModel W 𝒳).left, (inertiaModel W 𝒳).hom x = closedPoint W →
        φ.base (closedPoint V) ⤳ x) ∧ IsIso (φ.stalkMap (closedPoint V)) ∧
      IsLocalHom (integralMap hV) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let Z := X.baseChangeModel C
  let 𝒴 := 𝒳.baseChange (algebraMap K C) rfl Z (Iso.refl _)
  have : IsIntegral Z.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton Z.toOver.hom
  have : Nonempty ((genericFibre W).obj 𝒴.sch).left := by
    have hZ : Nonempty Z.toOver.left := inferInstance
    exact ⟨𝒴.generic.inv.left hZ.some⟩
  have : IsIso 𝒴.generic.hom.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒴.generic.hom))
  have : IsIntegral ((genericFibre W).obj 𝒴.sch).left :=
    isIntegral_of_isOpenImmersion 𝒴.generic.hom.left
  have : IsIntegral (inertiaModel W 𝒳).left :=
    smooth_model_integral_of_integral_generic (algebraMap W C) Subtype.val_injective 𝒴.sch
  let π := (inertiaModel W 𝒳).hom
  have : Smooth π := 𝒴.smooth
  have : IsProper π := 𝒴.proper
  have : GeometricallyConnected π := 𝒴.geometricallyConnected
  let s : Spec (.of W) := closedPoint W
  have : ConnectedSpace (π.fiber (closedPoint W)) :=
    inferInstanceAs (ConnectedSpace (π.fiber s))
  obtain ⟨_, _⟩ := inertiaModelGenericPoint_flat_mono W 𝒳 hF η hflat hmono
  obtain ⟨V, hV, φ, hgen, hξ, hstalk, hloc, -⟩ :=
    SpecialFibreStalk.exists_valuationSubring W π
      (GeometricTower.isCurveFunctionField_base K F hF).trdeg_eq_one _
      (inertiaModelGenericPoint_snd W 𝒳 η)
  have hφ : φ ≫ π = Spec.map (CommRingCat.ofHom (integralMap hV)) := by
    have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap V E))) := by
      refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap V E)).mpr ?_⟩
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap V E)).mp Subtype.val_injective]
      exact bot_le
    refine ext_of_isDominant (Spec.map (CommRingCat.ofHom (algebraMap V E))) ?_
    rw [← Category.assoc, hgen]
    change inertiaModelGenericPoint W 𝒳 η ≫ (inertiaModel W 𝒳).hom = _
    rw [inertiaModelGenericPoint_snd, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, algebraMap_comp_integralMap]
    rfl
  exact ⟨V, hV, φ, hgen, hφ, hξ, hstalk, hloc⟩

end SectionConjecture.Standard

end
