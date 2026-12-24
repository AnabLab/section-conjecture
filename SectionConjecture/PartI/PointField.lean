import SectionConjecture.PartI.MarkField
import SectionConjecture.PartI.PointSection
import SectionConjecture.PartI.FreeCover
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.TauCetiPlaces
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Defining a geometric point over finitely many coefficients

Choose a function whose only pole is the prescribed point.
Use its coefficients to descend the residues on the compositum.
-/

noncomputable section

namespace SectionConjecture.PartI

/-- A nonconstant function on a curve has a pole whose prolongation contains
the geometric constants. This supplies a geometric base point for the
graph comparisons in draft §8, Lemma 8.2 (`lem:graph`). -/
theorem exists_geometric_place {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) ∧
      ∃ a : F, algebraMap F (Ω F) a ∉ W := by
  have : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  obtain ⟨a, ha⟩ := WeilCurves.FunctionField.exists_transcendental K F
  obtain ⟨Q, hQ⟩ := WeilCurves.FunctionField.Place.exists_ord_neg ha
  obtain ⟨W, hW⟩ := exists_liesOver (Place.ofWC Q)
  refine ⟨W, coe_mem_of_liesOver hW, a, fun hm ↦ ?_⟩
  rcases (hW a).mp hm with hzero | hord
  · exact ha.ne_zero hzero
  · exact (not_le_of_gt hQ) hord

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem adjoin_constants_toSubfield (M : Subfield (Ω F)) :
    (IntermediateField.adjoin F (M : Set (Ω F))).toSubfield =
      M ⊔ (algebraMap F (Ω F)).fieldRange := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, ← RingHom.coe_fieldRange,
    Subfield.closure_eq, Subfield.closure_eq, sup_comm]

variable [CharZero K]

/-- A geometric place in draft Lemma 8.2 (`lem:graph`) can be specified by a
single function with that place as its only pole. Finitely many algebraic
constants suffice to write the function in the extension of constants. -/
theorem exists_point_pole_with_coefficients (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W) :
    ∃ (S : Finset (Kbar K F)) (x : Ω F), x ∈ geomField K F ∧ x ∉ W ∧
      (∀ M : Subfield (Ω F), (∀ a ∈ S, (a : Ω F) ∈ M) →
        x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange) ∧
      ∀ V : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ V) → x ∉ V →
        ∀ y ∈ geomField K F, y ∈ V ↔ y ∈ W := by
  let B := IntermediateField.adjoin (Kbar K F) (Set.range (algebraMap F (Ω F)))
  have hB : B.toSubfield = geomField K F := by
    have hr : Set.range (algebraMap (Kbar K F) (Ω F)) =
        ((Kbar K F).toSubfield : Set (Ω F)) := Subtype.range_coe
    change (IntermediateField.adjoin (Kbar K F) (Set.range (algebraMap F (Ω F)))).toSubfield = _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, hr,
      ← RingHom.coe_fieldRange, Subfield.closure_eq, Subfield.closure_eq]
  have hCB := isCurve_geometric_compositum hF B (hB.trans (sup_comm _ _))
  have : WeilCurves.FunctionField.IsFunctionField (Kbar K F) B := hCB.isFunctionField
  have : Algebra.EssFiniteType (Kbar K F) B := IntermediateField.fg_top_iff.mp hCB.fg
  have hTB := TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hCB.trdeg_eq_one
  let placeWC (V : ValuationSubring (Ω F)) (hV : ∀ c : Kbar K F, (c : Ω F) ∈ V)
      (hVproper : ∃ z : B, (z : Ω F) ∉ V) :
      WeilCurves.FunctionField.Place (Kbar K F) B :=
    ⟨V.comap B.val.toRingHom, fun e ↦ by
      obtain ⟨z, hz⟩ := hVproper
      exact hz (show z ∈ V.comap B.val.toRingHom from e ▸ trivial),
      fun c ↦ hV c⟩
  let place (V : ValuationSubring (Ω F)) (hV : ∀ c : Kbar K F, (c : Ω F) ∈ V)
      (hVproper : ∃ z : B, (z : Ω F) ∉ V) : TauCeti.Place (Kbar K F) B :=
    Place.tauCetiEquiv (AlgEquiv.refl) (Place.ofWC (placeWC V hV hVproper))
  have hmem (V : ValuationSubring (Ω F)) (hV : ∀ c : Kbar K F, (c : Ω F) ∈ V)
      (hVp : ∃ z : B, (z : Ω F) ∉ V) (z : B) : (z : Ω F) ∈ V ↔
      0 ≤ (place V hV hVp).ord z := by
    change z ∈ (placeWC V hV hVp).1 ↔
      0 ≤ (Place.tauCetiEquiv (AlgEquiv.refl)
        (Place.ofWC (placeWC V hV hVp))).ord ((AlgEquiv.refl : B ≃ₐ[Kbar K F] B) z)
    rw [Place.ord_tauCetiEquiv]
    change z ∈ (placeWC V hV hVp).1 ↔ 0 ≤ (placeWC V hV hVp).ord z
    rw [(placeWC V hV hVp).mem_iff_ord_nonneg]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, (placeWC V hV hVp).ord_zero]) id, Or.inr⟩
  have hWp : ∃ z : B, (z : Ω F) ∉ W := by
    obtain ⟨a, ha⟩ := hproper
    exact ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩, ha⟩
  let P := place W hWK hWp
  obtain ⟨x, hx, hpole⟩ := P.exists_ord_neg_and_forall_ne_ord_nonneg hTB
  have hxg : (x : Ω F) ∈ geomField K F := hB ▸ x.property
  classical
  obtain ⟨S, hcoeff⟩ := exists_geomField_support ({(x : Ω F)} : Finset (Ω F))
    (K := K) (by simpa using hxg)
  have hS (M : Subfield (Ω F)) (h : ∀ a ∈ S, (a : Ω F) ∈ M) :=
    hcoeff M h x (Finset.mem_singleton_self _)
  refine ⟨S, x, hxg, fun h ↦ hx.not_ge ((hmem W hWK hWp x).mp h), hS, ?_⟩
  intro V hV hxV y hy
  let Q := place V hV ⟨x, hxV⟩
  have hQP : Q = P := by
    by_contra hne
    exact hxV ((hmem V hV ⟨x, hxV⟩ x).mpr (hpole Q hne))
  let yB : B := ⟨y, show y ∈ B.toSubfield by rwa [hB]⟩
  exact (hmem V hV ⟨x, hxV⟩ yB).trans
    ((congrArg (fun Q : TauCeti.Place (Kbar K F) B ↦ 0 ≤ Q.ord yB) hQP).to_iff.trans
      (hmem W hWK hWp yB).symm)

private theorem residue_mem_of_point_pole (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W)
    {t : Ω F} (htW : t ∉ W)
    (hpole : ∀ V : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ V) → t ∉ V →
      ∀ y ∈ geomField K F, y ∈ V ↔ y ∈ W)
    (M : Subfield (Ω F)) (hKM : ∀ a : K, algebraMap K (Ω F) a ∈ M)
    (hMK : M ≤ (Kbar K F).toSubfield) (htM : t ∈ M ⊔ (algebraMap F (Ω F)).fieldRange)
    {y : Ω F} (hyM : y ∈ M ⊔ (algebraMap F (Ω F)).fieldRange) (hyW : y ∈ W) :
    ∃ c : M, W.valuation (y - (c : Ω F)) < 1 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : Algebra K M := ((algebraMap K (Ω F)).codRestrict M hKM).toAlgebra
  have : IsScalarTower K M (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic K M := ⟨fun z ↦
    (isAlgebraic_algebraMap_iff M.subtype.injective).mp (mem_algebraicClosure_iff.mp (hMK z.property))⟩
  let f := IsScalarTower.toAlgHom K F (Ω F)
  let B := IntermediateField.adjoin M (Set.range f)
  have hB : B.toSubfield = M ⊔ (algebraMap F (Ω F)).fieldRange := by
    have hr : Set.range (algebraMap M (Ω F)) = (M : Set (Ω F)) := Subtype.range_coe
    change (IntermediateField.adjoin M (Set.range (algebraMap F (Ω F)))).toSubfield = _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, hr,
      ← RingHom.coe_fieldRange, Subfield.closure_eq, Subfield.closure_eq]
  have hCB := isCurve_adjoin_of_algebraic_constants (C := M) hF f
  have hBC : B.toSubfield ≤ geomField K F := hB.le.trans (sup_le_sup_right hMK _)
  let : Algebra F B := ((algebraMap F (Ω F)).codRestrict B.toSubfield fun a ↦
    IntermediateField.subset_adjoin M (Set.range f) ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower F B (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap F B).injective
  have : Module.IsTorsionFree B (Ω F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr B.val.injective
  have : IsAlgClosure B (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) B⟩
  have : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨W.comap (algebraMap F (Ω F)), by
      obtain ⟨a, ha⟩ := hproper
      exact fun he ↦ ha (show a ∈ W.comap (algebraMap F (Ω F)) from he ▸ trivial),
      fun k ↦ by
        change algebraMap F (Ω F) (algebraMap K F k) ∈ W
        rw [← IsScalarTower.algebraMap_apply]
        exact hWK (algebraMap K (Kbar K F) k)⟩
  have hWQ : LiesOver K F W (Place.ofWC Q) := fun _ ↦ Q.mem_iff_ord_nonneg
  let yW : W := ⟨y, hyW⟩
  obtain ⟨c, hc, hres⟩ := exists_residue_eq_of_liesOver_curve hF hWQ yW
  let cW : Kbar K F →+* W := (Kbar K F).val.toRingHom.codRestrict W.toSubring hWK
  have hval : W.valuation (y - (c : Ω F)) < 1 := by
    apply (W.valuation_lt_one_iff (yW - cW c)).mp
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hres
  have hfix (σ : Gal(Ω F / B)) (z : Ω F) (hz : z ∈ M ⊔ (algebraMap F (Ω F)).fieldRange) :
      σ z = z := σ.commutes (⟨z, show z ∈ B.toSubfield by rwa [hB]⟩ : B)
  have hfixed (σ : Gal(Ω F / B)) : σ (c : Ω F) = c := by
    let V := W.comap σ.toRingHom
    let γ := res K F (σ.restrictScalars F)
    have hγ (a : Kbar K F) : σ (a : Ω F) = (γ a : Ω F) :=
      (res_apply_coe K F (σ.restrictScalars F) a).symm
    have hVK (a : Kbar K F) : (a : Ω F) ∈ V := by
      change σ (a : Ω F) ∈ W
      rw [hγ a]
      exact hWK _
    have htV : t ∉ V := by
      change σ t ∉ W
      rwa [hfix σ t htM]
    have hlt (z : Ω F) (hz : z ∈ geomField K F) (hzlt : W.valuation z < 1) :
        W.valuation (σ z) < 1 := by
      by_cases hz0 : z = 0
      · simpa only [hz0, map_zero] using hzlt
      have hv0 : 0 < W.valuation z := zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr hz0)
      have hsv0 : 0 < W.valuation (σ z) :=
        zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr ((map_ne_zero σ).mpr hz0))
      have h := hpole V hVK htV z⁻¹ (inv_mem hz)
      change (σ (z⁻¹) ∈ W ↔ z⁻¹ ∈ W) at h
      simp only [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv0, inv_le_one₀ hsv0] at h
      exact lt_of_not_ge (fun hh ↦ hzlt.not_ge (h.mp hh))
    have hyg : y ∈ geomField K F := hBC (hB.symm ▸ hyM)
    have hcg : (c : Ω F) ∈ geomField K F :=
      (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) c.property
    have hz := hlt (y - c) (sub_mem hyg hcg) hval
    rw [map_sub, hfix σ y hyM, hγ c] at hz
    have hres' : IsLocalRing.residue W yW = IsLocalRing.residue W (cW (γ c)) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact hz
    have hγc : γ c = c := ((IsLocalRing.residue W).comp cW).injective
      (hres'.symm.trans hres)
    simpa only [hγc] using hγ c
  obtain ⟨cB, hcB⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (k := B) (c : Ω F)).mpr hfixed)
  have hcM : IsAlgebraic M cB := by
    apply (isAlgebraic_algebraMap_iff (algebraMap B (Ω F)).injective).mp
    rw [hcB]
    exact (mem_algebraicClosure_iff.mp c.property).tower_top M
  obtain ⟨d, hd⟩ := hCB.algClosed cB hcM
  have hd' : (d : Ω F) = c :=
    (congrArg (algebraMap B (Ω F)) hd).trans hcB
  exact ⟨d, by rwa [hd']⟩

/-- After adjoining the coefficients of a unique pole for a geometric point,
every residue on the resulting function field is the residue of an extended
constant. This gives the field of definition of the point in draft Lemma 8.2
(`lem:graph`). -/
theorem exists_point_residue_coefficients (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W) :
    ∃ S : Finset (Kbar K F), ∀ M : Subfield (Ω F),
      (∀ a : K, algebraMap K (Ω F) a ∈ M) → M ≤ (Kbar K F).toSubfield →
      (∀ a ∈ S, (a : Ω F) ∈ M) →
      ∀ y ∈ M ⊔ (algebraMap F (Ω F)).fieldRange, y ∈ W →
        ∃ c : M, W.valuation (y - (c : Ω F)) < 1 := by
  obtain ⟨S, t, -, htW, hM, hpole⟩ :=
    exists_point_pole_with_coefficients hF W hWK hproper
  exact ⟨S, fun M hKM hMK hS y hy hW ↦
    residue_mem_of_point_pole hF W hWK hproper htW hpole M hKM hMK (hM M hS) hy hW⟩

/-- The selected geometric point is rational over the chosen field of
definition, expressed by its residue field (draft §8, `lem:graph`). -/
def PointDefinedOver (W : ValuationSubring (Ω F)) {L : Type} [Field L]
    (i : L →+* Kbar K F) : Prop :=
  let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
  (∀ c : Kbar K F, (c : Ω F) ∈ W) ∧ (∃ a : F, algebraMap F (Ω F) a ∉ W) ∧
    ∀ y ∈ M ⊔ (algebraMap F (Ω F)).fieldRange, y ∈ W →
      ∃ c : M, W.valuation (y - (c : Ω F)) < 1

/-- Adjoining the coefficients of a function with a unique pole defines
the corresponding geometric point over the enlarged field. -/
theorem exists_point_support (hF : IsCurveFunctionField K F) (W : ValuationSubring (Ω F))
    (hc : ∀ c : Kbar K F, (c : Ω F) ∈ W) (hn : ∃ a : F, algebraMap F (Ω F) a ∉ W) :
    ∃ S : Set (Kbar K F), S.Finite ∧
      ∀ (L : Type) [Field L] (jK : K →+* L) (i : L →+* Kbar K F),
        (∀ a : K, i (jK a) = algebraMap K (Kbar K F) a) →
        (∀ x ∈ S, ∃ t : L, i t = x) → PointDefinedOver W i := by
  obtain ⟨S, hS⟩ := exists_point_residue_coefficients hF W hc hn
  refine ⟨S, S.finite_toSet, ?_⟩
  intro L _ jK i hi hL
  let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
  refine ⟨hc, hn, hS M ?_ ?_ ?_⟩
  · intro a
    exact ⟨jK a, congrArg (fun z : Kbar K F ↦ (z : Ω F)) (hi a)⟩
  · rintro _ ⟨a, rfl⟩
    exact (i a).property
  · intro x hx
    obtain ⟨t, rfl⟩ := hL x hx
    exact ⟨t, rfl⟩

end SectionConjecture.PartI
