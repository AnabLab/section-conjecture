import SectionConjecture.Standard.GeometricTower
import TauCeti.FieldTheory.KrullTopology

/-!
# The action of the geometric pro-p group on the tower
-/

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open IntermediateField

private theorem continuous_forget {k L : Type} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] (E : IntermediateField k L) :
    Continuous (AlgEquiv.restrictScalarsHom k : Gal(L/E) →* Gal(L/k)) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun U hU ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hM, hMU⟩ := hU
  have hfg : Algebra.EssFiniteType k M := inferInstance
  rw [essFiniteType_iff, fg_def] at hfg
  obtain ⟨s, hs, rfl⟩ := hfg
  rw [krullTopology_mem_nhds_one_iff]
  have := hs.to_subtype
  refine ⟨adjoin E s, finiteDimensional_adjoin (fun x _ ↦
    (Algebra.IsIntegral.isIntegral (R := k) x).tower_top), fun σ hσ ↦ hMU ?_⟩
  let τ := σ.restrictScalars k
  have hfix : (adjoin k s).toSubfield ≤ τ.toRingHom.eqLocusField (RingHom.id _) := by
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · exact τ.commutes a
    · exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ x (subset_adjoin E s hx)
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun _ hx ↦ hfix hx

variable (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ) [CharZero F]

private def geomEquiv : Gal(Ω F/base K F) ≃* (res K F).ker :=
  (base K F).fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr (fixing_base K F))

private theorem continuous_geomEquiv : Continuous (geomEquiv K F) :=
  (continuous_forget (base K F)).subtype_mk _

private def geomMap : Gal(Ω F/base K F) →* GeomProP K F p :=
  (project K F p).comp (geomEquiv K F).toMonoidHom

private theorem geomMap_surjective : Function.Surjective (geomMap K F p) :=
  (project_surjective K F p).comp (geomEquiv K F).surjective

private theorem geomMap_ker :
    (geomMap K F p).ker =
      (AlgEquiv.restrictNormalHom (cover K F p) :
        Gal(Ω F/base K F) →* Gal(cover K F p/base K F)).ker := by
  ext σ
  rw [MonoidHom.mem_ker, geomMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← mem_towerKernel, ← fixing_cover, IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes σ (cover K F p) x).trans (h x.val x.property)
  · intro h x hx
    let y : cover K F p := ⟨x, hx⟩
    have hh := AlgEquiv.restrictNormal_commutes σ (cover K F p) y
    change algebraMap (cover K F p) (Ω F)
      ((AlgEquiv.restrictNormalHom (cover K F p)) σ y) = _ at hh
    rw [h] at hh
    exact hh.symm

private def actionEquiv : GeomProP K F p ≃* Gal(cover K F p/base K F) :=
  (QuotientGroup.quotientKerEquivOfSurjective (geomMap K F p)
    (geomMap_surjective K F p)).symm.trans
      (QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective (Ω F))
        (geomMap_ker K F p))

private theorem actionEquiv_apply (σ : Gal(Ω F/base K F)) :
    actionEquiv K F p (geomMap K F p σ) =
      AlgEquiv.restrictNormalHom (cover K F p) σ := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (geomMap K F p)
    (geomMap_surjective K F p)
  unfold actionEquiv
  rw [MulEquiv.trans_apply]
  change (QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective (Ω F))
    (geomMap_ker K F p)) (e.symm (e (QuotientGroup.mk σ))) = _
  rw [e.symm_apply_apply]
  rfl

private theorem continuous_restrict {k R L : Type} [Field k] [Field R] [Field L]
    [Algebra k R] [Algebra R L] [Algebra k L] [IsScalarTower k R L] [Normal k R] :
    Continuous (AlgEquiv.restrictNormalHom R : Gal(L/k) →* Gal(R/k)) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun U hU ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hM, hMU⟩ := hU
  rw [krullTopology_mem_nhds_one_iff]
  let i := IsScalarTower.toAlgHom k R L
  refine ⟨M.map i, ?_, fun σ hσ ↦ hMU ?_⟩
  · exact (M.equivMap i).toLinearEquiv.finiteDimensional
  · apply (IntermediateField.mem_fixingSubgroup_iff ..).mpr
    intro x hx
    apply (algebraMap R L).injective
    rw [show algebraMap R L (AlgEquiv.restrictNormalHom R σ x) =
      σ (algebraMap R L x) from AlgEquiv.restrictNormal_commutes σ R x]
    exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ _ ⟨x, hx, rfl⟩

private theorem continuous_actionEquiv : Continuous (actionEquiv K F p) := by
  have hq : Topology.IsQuotientMap (geomMap K F p) :=
    .of_surjective_continuous (geomMap_surjective K F p)
      ((continuous_project K F p).comp (continuous_geomEquiv K F))
  rw [hq.continuous_iff, show actionEquiv K F p ∘ geomMap K F p = _
    from funext (actionEquiv_apply K F p)]
  exact continuous_restrict

/-- The pro-`p` geometric group acts as the full Galois group of the tower. -/
def galoisEquiv : GeomProP K F p ≃ₜ* Gal(cover K F p/base K F) := by
  let : T2Space Gal(cover K F p/base K F) := krullTopology_t2
  exact ⟨actionEquiv K F p, continuous_actionEquiv K F p,
    (Continuous.homeoOfEquivCompactToT2 (f := (actionEquiv K F p).toEquiv)
      (continuous_actionEquiv K F p)).continuous_invFun⟩

scoped instance : MulSemiringAction (GeomProP K F p) (cover K F p) :=
  MulSemiringAction.compHom _ (galoisEquiv K F p).toMulEquiv.toMonoidHom

/-- Every field element has a locally constant orbit map. -/
theorem orbit (x : cover K F p) :
    IsLocallyConstant fun g : GeomProP K F p ↦ g • x :=
  (Algebra.IsIntegral.isIntegral (R := base K F) x).isLocallyConstant_apply.comp_continuous
    (galoisEquiv K F p).continuous
/-- The action of a projected element agrees with that of its lift on the tower. -/
theorem project_smul (g : (res K F).ker) (x : cover K F p) :
    (↑(project K F p g • x) : Ω F) = g.val x := by
  obtain ⟨σ, rfl⟩ := (geomEquiv K F).surjective g
  change (actionEquiv K F p (geomMap K F p σ) x).val = σ x
  rw [actionEquiv_apply]
  exact AlgEquiv.restrictNormal_commutes σ (cover K F p) x

/-- The geometric group fixes the base pointwise. -/
theorem smul_base (g : GeomProP K F p) (x : base K F) :
    g • algebraMap (base K F) (cover K F p) x = algebraMap (base K F) (cover K F p) x :=
  (galoisEquiv K F p g).commutes x

/-- The geometric group acts trivially on the algebraic constants. -/
theorem smul_constant (g : GeomProP K F p) (c : Kbar K F) :
    g • algebraMap (Kbar K F) (cover K F p) c = algebraMap (Kbar K F) (cover K F p) c :=
  smul_base K F p g (constantMap K F c)

/-- Every invariant element of the tower belongs to the geometric base. -/
theorem mem_base_of_fixed (x : cover K F p) (hx : ∀ g : GeomProP K F p, g • x = x) :
    x.val ∈ base K F := by
  apply (mem_fixedField_iff _ _).mpr
  intro σ hσ
  exact (project_smul K F p ⟨σ, hσ⟩ x).symm.trans (congrArg Subtype.val (hx _))

/-- The action of an absolute Galois element on the tower. -/
def act (σ : Gal(Ω F/F)) : cover K F p ≃+* cover K F p :=
  (σ.restrictNormal (cover K F p)).toRingEquiv

/-- The arithmetic action agrees with the action on the ambient algebraic closure. -/
theorem act_apply (σ : Gal(Ω F/F)) (x : cover K F p) :
    (act K F p σ x).val = σ x :=
  AlgEquiv.restrictNormal_apply _ σ x

/-- The arithmetic action restricts on the constants to the prescribed Galois action. -/
theorem act_constant (σ : Gal(Ω F/F)) (c : Kbar K F) :
    act K F p σ (algebraMap (Kbar K F) (cover K F p) c) =
      algebraMap (Kbar K F) (cover K F p) (res K F σ c) := by
  apply Subtype.ext
  exact (act_apply K F p σ _).trans (res_apply_coe K F σ c).symm

/-- Arithmetic automorphisms intertwine the geometric action with its conjugate. -/
theorem act_smul (σ : Gal(Ω F/F)) (g : GeomProP K F p) (x : cover K F p) :
    act K F p σ (g • x) =
      conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ) g • act K F p σ x := by
  obtain ⟨d, rfl⟩ := project_surjective K F p g
  apply Subtype.ext
  rw [← project_conj, act_apply, project_smul, project_smul, act_apply]
  change σ (d.val x.val) = σ (d.val (σ.symm (σ x.val)))
  rw [σ.symm_apply_apply]

/-- Compatibility with inverse conjugation, as used in cohomological pullback. -/
theorem act_inv_smul (σ : Gal(Ω F/F)) (g : GeomProP K F p) (x : cover K F p) :
    act K F p σ (((conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ))⁻¹ g) • x) =
      g • act K F p σ x := by
  rw [act_smul]
  simp

end

end SectionConjecture.Standard.GeometricTower
