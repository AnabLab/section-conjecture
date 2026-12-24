import SectionConjecture.PartI.PointedRestrictionMap
import SectionConjecture.Curves.FrobeniusTwist
import SectionConjecture.PartI.MarkedExtension

/-!
# Comparing a prescribed compositum with a marked extension

The restriction on arithmetic fundamental groups in draft §8, Lemma 8.2
(`lem:graph`), applies to any model of the compositum with its chosen embedding.
-/

namespace SectionConjecture.PartI
section

variable {K F L E : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  [Field L] [Field E] [Algebra L E]

/-- Compare the compositum in the proof of Lemma 8.2 (`lem:graph`) with any prescribed model
of it over the coefficient field. The closure comparison extends the prescribed embedding
of function fields and transports the algebraic constants. -/
theorem exists_marked_extension_fields_of_compositum (hF : IsCurveFunctionField K F)
    (i₀ : L →+* Kbar K F) (hK : ∀ a : K, ∃ t : L, i₀ t = algebraMap K (Kbar K F) a)
    (κ : E →+* Ω F) (hκ : ∀ t : L, κ (algebraMap L E t) = (i₀ t : Ω F))
    (hE : κ.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₀).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange) :
    ∃ jK : K →+* L, (∀ a, i₀ (jK a) = algebraMap K (Kbar K F) a) ∧
      IsCurveFunctionField L E ∧ genus L E = genus K F ∧
      ∃ (e : Ω F ≃+* Ω E) (w : Kbar K F ≃+* Kbar L E),
        (∀ y : E, e (κ y) = algebraMap E (Ω E) y) ∧
        (∀ a : Kbar K F, e a = (w a : Ω E)) ∧
        (∀ a : L, w (i₀ a) = algebraMap L (Kbar L E) a) ∧
        (algebraMap E (Ω E)).fieldRange = (algebraMap L (Ω E)).fieldRange ⊔
          (algebraMap F (Ω F)).fieldRange.map e.toRingHom := by
  let jK' : K →+* i₀.fieldRange :=
    (algebraMap K (Kbar K F)).codRestrict i₀.fieldRange.toSubring hK
  let jK := i₀.rangeRestrictFieldEquiv.symm.toRingHom.comp jK'
  have hjK (a : K) : i₀ (jK a) = algebraMap K (Kbar K F) a :=
    congrArg Subtype.val (i₀.rangeRestrictFieldEquiv.apply_symm_apply (jK' a))
  obtain ⟨E', _, _, hE', hgE', e₀, w₀, hwe, hwL, hbase⟩ :=
    exists_marked_extension_fields hF jK i₀ hjK
  let iΩ := (Kbar K F).val.toRingHom.comp i₀
  have hLcomp : e₀.toRingHom.comp iΩ = algebraMap L (Ω E') := by
    ext a
    change e₀ ((i₀ a : Kbar K F) : Ω F) = algebraMap L (Ω E') a
    rw [hwe, hwL]
    rfl
  let v : E →+* Ω E' := e₀.toRingHom.comp κ
  let v' : E' →+* Ω E' := algebraMap E' (Ω E')
  have hv : v.fieldRange = v'.fieldRange := by
    change (e₀.toRingHom.comp κ).fieldRange = _
    rw [← RingHom.map_fieldRange, hE, Subfield.map_sup, RingHom.map_fieldRange, hLcomp]
    exact hbase.symm
  let r₀ : E ≃+* E' := (v.rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr hv)).trans v'.rangeRestrictFieldEquiv.symm
  have hr (y : E) : algebraMap E' (Ω E') (r₀ y) = e₀ (κ y) :=
    congrArg Subtype.val (v'.rangeRestrictFieldEquiv.apply_symm_apply
      ((RingEquiv.subfieldCongr hv) (v.rangeRestrictFieldEquiv y)))
  let r : E ≃ₐ[L] E' := AlgEquiv.ofRingEquiv (f := r₀) fun a ↦
    v'.injective ((hr _).trans ((congrArg e₀ (hκ a)).trans
      (DFunLike.congr_fun hLcomp a)))
  have hcurve : IsCurveFunctionField L E := by
    let : Algebra.EssFiniteType L E' := IntermediateField.fg_top_iff.mp hE'.fg
    refine ⟨IntermediateField.fg_top_iff.mpr
      (Algebra.EssFiniteType.of_surjective r.symm.toAlgHom r.symm.surjective), ?_, ?_⟩
    · have htr := (trdeg_le_of_injective r.toAlgHom r.injective).antisymm
        (trdeg_le_of_injective r.symm.toAlgHom r.symm.injective)
      exact htr.trans hE'.trdeg_eq_one
    · intro x hx
      obtain ⟨a, ha⟩ := hE'.algClosed (r x) (hx.algHom r.toAlgHom)
      exact ⟨a, r.injective ((r.commutes a).trans ha)⟩
  have hgen : genus L E = genus K F := by
    rw [genus_eq_tauCeti L E, ← hgE', genus_eq_tauCeti L E']
    exact Curves.genus_eq_of_ringEquiv (RingEquiv.refl L) r.toRingEquiv r.commutes
  let u := IsAlgClosure.equivOfEquiv (Ω E') (Ω E) r.symm.toRingEquiv
  have hu (x : E') : u (algebraMap E' (Ω E') x) = algebraMap E (Ω E) (r.symm x) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  let uL : Ω E' ≃ₐ[L] Ω E := AlgEquiv.ofRingEquiv (f := u) fun a ↦ by
    rw [IsScalarTower.algebraMap_apply L E', hu, r.symm.commutes,
      ← IsScalarTower.algebraMap_apply L E]
  let e := e₀.trans u
  let w := w₀.trans uL.algebraicClosure.toRingEquiv
  have he (y : E) : e (κ y) = algebraMap E (Ω E) y := by
    change u (e₀ (κ y)) = _
    rw [← hr y, hu]
    exact congrArg (algebraMap E (Ω E)) (r.symm_apply_apply y)
  have heL (a : L) : e (iΩ a) = algebraMap L (Ω E) a := by
    change e ((i₀ a : Kbar K F) : Ω F) = _
    rw [← hκ, he, ← IsScalarTower.algebraMap_apply L E]
  refine ⟨jK, hjK, hcurve, hgen, e, w, he, ?_, ?_, ?_⟩
  · intro a
    change u (e₀ a) = u (w₀ a : Ω E')
    rw [hwe]
  · intro a
    change uL.algebraicClosure (w₀ (i₀ a)) = _
    rw [hwL, AlgEquiv.commutes]
  · have hleft : e.toRingHom.comp κ = algebraMap E (Ω E) := RingHom.ext he
    have hright : e.toRingHom.comp iΩ = algebraMap L (Ω E) := RingHom.ext heL
    rw [← hleft, ← RingHom.map_fieldRange, hE, Subfield.map_sup, RingHom.map_fieldRange, hright]

end

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

variable {K F L : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field L] [CharZero L]

set_option maxHeartbeats 400000 in
/-- To prove a property of the compositum with its inclusion in `Ω F`, one may
work with the field and the comparison of a marked constant extension.
The comparison identifies geometric groups by descent of finite étale covers. -/
theorem of_markedConstantExtension (hF : IsCurveFunctionField K F)
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)
    {E' : Type} [Field E'] [Algebra L E'] (hE : IsCurveFunctionField L E')
    (hgE : genus L E' = genus K F) (e : Ω F ≃+* Ω E') (w : Kbar K F ≃+* Kbar L E')
    (hwe : ∀ a : Kbar K F, e a = (w a : Ω E'))
    (hwL : ∀ a : L, w (i a) = algebraMap L (Kbar L E') a)
    (hbase : (algebraMap E' (Ω E')).fieldRange = (algebraMap L (Ω E')).fieldRange ⊔
      (algebraMap F (Ω F)).fieldRange.map e.toRingHom)
    {P : ∀ (E : Type) [Field E] [Algebra L E], (E →+* Ω F) → Prop}
    (hP : ∀ B : MarkedConstantExtension i,
      P B.fieldType (B.e.symm.toRingHom.comp (algebraMap B.fieldType (Ω B.fieldType)))) :
    P E' (e.symm.toRingHom.comp (algebraMap E' (Ω E'))) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero E' := charZero_of_injective_algebraMap (algebraMap L E').injective
  have he : (algebraMap F (Ω F)).fieldRange.map e.toRingHom ≤
      (algebraMap E' (Ω E')).fieldRange := by rw [hbase]; exact le_sup_right
  obtain ⟨j, hjc, hj⟩ := exists_continuous_restriction e.toRingHom he
  let : Algebra K L := jK.toAlgebra
  let : Algebra L (Kbar K F) := i.toAlgebra
  have : IsScalarTower K L (Kbar K F) := .of_algebraMap_eq fun a ↦ (hi a).symm
  let wL : Kbar K F ≃ₐ[L] Kbar L E' := AlgEquiv.ofRingEquiv (f := w) hwL
  let γ₀ : Gal(Kbar K F / L) →* GK K F := AlgEquiv.restrictScalarsHom K
  have hγ₀i : Function.Injective γ₀ := fun g h he ↦ AlgEquiv.ext fun a ↦ DFunLike.congr_fun he a
  obtain ⟨γ, hγi, hγc, hγr, hγcomm⟩ := transfer_constants hE γ₀.range
    (RingHom.id (Kbar K F)) γ₀ hγ₀i rfl (fun _ _ ↦ rfl) e.toRingHom wL hwe j hjc hj
  have hγact (g : GK L E') (a : Kbar K F) : w (γ g a) = g (w a) := by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hE g
    apply Subtype.ext
    calc
      (w (γ (res L E' σ) a) : Ω E') = e (j σ (a : Ω F)) := by
        rw [← hwe, ← hγcomm, res_apply_coe]
      _ = σ (e a) := hj _ _
      _ = (res L E' σ (w a) : Ω E') := by rw [hwe, res_apply_coe]
  have hγ_range (g : GK K F) : g ∈ γ.range ↔ ∀ a : L, g (i a) = i a := by
    rw [hγr]
    constructor
    · rintro ⟨σ, rfl⟩ a
      exact σ.commutes a
    · intro hg
      let gL : Gal(Kbar K F / L) := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hg
      exact ⟨gL, AlgEquiv.ext fun _ ↦ rfl⟩
  have hiΩ : (algebraMap L (Ω E')).comp jK = e.toRingHom.comp (algebraMap K (Ω F)) := by
    ext a
    change algebraMap L (Ω E') (jK a) = e (algebraMap K (Ω F) a)
    change _ = e ((algebraMap K (Kbar K F) a : Kbar K F) : Ω F)
    rw [hwe, ← hi a, hwL]
    rfl
  let H : OpenSubgroup (Pi1 K F) := ⊤
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [show H.toSubgroup = ⊤ from rfl, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr fun g ↦ by
      obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
      exact ⟨(σ : Pi1 K F), rfl⟩
  have hFtop : (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield =
      (algebraMap F (Ω F)).fieldRange := by
    rw [show H.toSubgroup = ⊤ from rfl, Subgroup.comap_top]
    ext x
    change x ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(Ω F / F)) ↔
      x ∈ Set.range (algebraMap F (Ω F))
    rw [IntermediateField.mem_fixedField_iff, InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun h σ ↦ h σ (Subgroup.mem_top _), fun h σ _ ↦ h σ⟩
  have hbase' : (algebraMap E' (Ω E')).fieldRange = (algebraMap L (Ω E')).fieldRange ⊔
      (IntermediateField.fixedField
        (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield.map
          e.toRingHom := by rwa [hFtop]
  have hker : (inertiaKernel K F).comap j = inertiaKernel L E' := by
    refine le_antisymm ?_ (inertiaKernel_le_comap_restriction hF jK e.toRingHom hiΩ j hjc hj)
    intro σ hσ
    have hr : res L E' σ = 1 := by
      apply hγi
      rw [← hγcomm, map_one]
      exact inertiaKernel_le_ker_res hσ
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hE jK e.toRingHom hiΩ hbase'
      σ hr (j σ) hσ (hj σ)
  have hjr : j.range = γ.range.comap (res K F) := by
    ext σ
    change (∃ τ, j τ = σ) ↔ res K F σ ∈ γ.range
    refine ⟨?_, fun hσ ↦ ?_⟩
    · rintro ⟨τ, rfl⟩
      rw [hγcomm]
      exact ⟨_, rfl⟩
    let s : RingAut (Ω E') := e.symm.trans (σ.toRingEquiv.trans e)
    have hse (x : Ω F) : s (e x) = e (σ x) := by
      change e (σ (e.symm (e x))) = e (σ x)
      rw [e.symm_apply_apply]
    have hfix : (algebraMap E' (Ω E')).fieldRange ≤ s.toRingHom.eqLocusField (RingHom.id _) := by
      rw [hbase]
      refine sup_le ?_ ?_
      · rintro _ ⟨a, rfl⟩
        have ha : e (i a : Ω F) = algebraMap L (Ω E') a := by
          rw [hwe, hwL]
          rfl
        change s (algebraMap L (Ω E') a) = algebraMap L (Ω E') a
        rw [← ha, hse, ← res_apply_coe, (hγ_range _).mp hσ a]
      · rintro _ ⟨x, ⟨a, rfl⟩, rfl⟩
        change s (e (algebraMap F (Ω F) a)) = e (algebraMap F (Ω F) a)
        rw [hse, σ.commutes]
    let τ : Gal(Ω E' / E') := AlgEquiv.ofRingEquiv (f := s) fun a ↦ hfix ⟨a, rfl⟩
    exact ⟨τ, AlgEquiv.ext fun x ↦ e.injective ((hj τ x).trans (hse x))⟩
  have hgeom (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
      ∃ τ ∈ (res L E').ker, j τ = σ := by
    have hσj : σ ∈ j.range := by
      rw [hjr, Subgroup.mem_comap, MonoidHom.mem_ker.mp hσ]
      exact γ.range.one_mem
    obtain ⟨τ, rfl⟩ := hσj
    refine ⟨τ, MonoidHom.mem_ker.mpr (hγi ?_), rfl⟩
    rw [← hγcomm, map_one]
    exact MonoidHom.mem_ker.mp hσ
  obtain ⟨ι, hιi, hιg, hιcomm, hιr, hιj⟩ := exists_pi1_restriction H γ j hjc hγcomm
    (surjective_res_of_curve hE) (fun _ ↦ Subgroup.mem_top _) hker (fun σ hσ _ ↦ hgeom σ hσ)
  rw [show H.toSubgroup = ⊤ from rfl, inf_top_eq] at hιg
  rw [show H.toSubgroup = ⊤ from rfl, top_inf_eq] at hιr
  exact hP ⟨E', hE, hgE, e, w, hwe, hwL, hbase, γ, hγi, hγc, hγact, hγ_range,
    j, hjc, hj, hjr, ι, hιi, hιcomm, hιg, hιr, hιj⟩

/-- Construct the comparison at a field of definition of a point or graph
condition before choosing the Abel map. Draft §8, `lem:graph`. -/
theorem exists_markedConstantExtension (hF : IsCurveFunctionField K F)
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a) :
    Nonempty (MarkedConstantExtension i) := by
  obtain ⟨E', _, _, hE, hgE, e, w, hwe, hwL, hbase⟩ := exists_marked_extension_fields hF jK i hi
  exact of_markedConstantExtension hF jK i hi hE hgE e w hwe hwL hbase
    (P := fun _ _ _ _ ↦ Nonempty (MarkedConstantExtension i)) (fun B ↦ ⟨B⟩)

/-- For the base change of marks in draft §8, work on the given model of
the compositum via the comparison of absolute and geometric groups. -/
theorem markedConstantExtension_induction (hF : IsCurveFunctionField K F)
    (i : L →+* Kbar K F) (hK : ∀ a : K, ∃ t : L, i t = algebraMap K (Kbar K F) a)
    {E : Type} [Field E] [Algebra L E] (κ : E →+* Ω F)
    (hκ : ∀ t : L, κ (algebraMap L E t) = (i t : Ω F))
    (hE : κ.fieldRange =
      ((Kbar K F).val.toRingHom.comp i).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange)
    {P : ∀ (E : Type) [Field E] [Algebra L E], (E →+* Ω F) → Prop}
    (hP : ∀ (j : K →+* L), (∀ a, i (j a) = algebraMap K (Kbar K F) a) →
      ∀ B : MarkedConstantExtension i,
        P B.fieldType (B.e.symm.toRingHom.comp (algebraMap B.fieldType (Ω B.fieldType)))) :
    P E κ := by
  obtain ⟨j, hj, hE', hg, ε, ω, hεκ, hε, hω, hbase⟩ :=
    exists_marked_extension_fields_of_compositum hF i hK κ hκ hE
  have heq : κ = ε.symm.toRingHom.comp (algebraMap E (Ω E)) := by
    ext y
    exact (ε.symm_apply_eq.mpr (hεκ y).symm).symm
  rw [heq]
  exact of_markedConstantExtension hF j i hj hE' hg ε ω hε hω hbase (P := P) (hP j hj)

end SectionConjecture.PartI
