import SectionConjecture.PartI.PointedRestriction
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
