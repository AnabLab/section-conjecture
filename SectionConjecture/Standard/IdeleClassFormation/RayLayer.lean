import SectionConjecture.Standard.IdeleClassFormation.GaloisClosure
import SectionConjecture.Standard.IdeleClassFormation.UnitComparison

/-!
# Ray class fields in the extension unramified outside S

For a finite intermediate field F and a modulus supported above S, the ray class
field of F still lies in the extension unramified outside S. The open subgroup
fixing it gives a norm on levels whose image is the ray subgroup.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain PartI IntermediateField TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ)
  (F : IntermediateField K (SeparableClosure K)) [NumberField F] (𝔪 : Modulus F)

local notation "Nₛ" => ramKernel K (SeparableClosure K) S

/-- A ray class field of a layer unramified outside S is fixed by the
ramification kernel if the finite support of its modulus lies above S. -/
theorem ramKernel_le_fixingSubgroup_rayClassFieldOver
    (hF : Nₛ ≤ F.fixingSubgroup) (hm : (𝔪.support : Set _) ⊆ placesAboveS F S) :
    Nₛ ≤ (rayClassFieldOver K 𝔪).fixingSubgroup := by
  let E := rayClassFieldOver K 𝔪
  let := algebraRayClassFieldOver K 𝔪
  have := isScalarTower_right_rayClassFieldOver K 𝔪
  have h : inertiaOutside K (SeparableClosure K) S ⊆ E.fixingSubgroup := by
    apply inertiaOutside_subset_fixingSubgroup S F E (fun σ hσ x ↦ hF hσ x)
    intro Q hQ
    apply isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support
    intro hmem
    obtain ⟨p, hp, hpQ⟩ := Ideal.IsPrime.prod_mem_iff.mp (hm hmem)
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap, map_natCast] at hpQ
    exact hQ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 hpQ
  apply Subgroup.topologicalClosure_minimal _ _ (InfiniteGalois.fixingSubgroup_isClosed E)
  rw [Subgroup.normalClosure, Subgroup.closure_le]
  intro x hx
  obtain ⟨τ, hτ, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨γ, rfl⟩ := isConj_iff.mp hconj
  exact h (autCongr_inertiaOutside γ S hτ)

/-- Realize a ray subgroup of the ground level by a norm from an open
subgroup containing the ramification kernel. -/
theorem exists_ray_levelNorm {U : OpenSubgroup (AbsoluteGaloisGroup K)}
    (hF : fixedField U.toSubgroup = F) (hU : Nₛ ≤ U.toSubgroup)
    (hm : (𝔪.support : Set _) ⊆ placesAboveS F S) :
    ∃ (V : OpenSubgroup (AbsoluteGaloisGroup K)) (_ : Nₛ ≤ V.toSubgroup) (hV : V ≤ U),
      ∀ a ∈ ((globalFormation K).levelNorm hV).range,
        ((ideleClassLevelEquiv hF).symm a).toMul ∈ raySubgroup 𝔪 := by
  let E := rayClassFieldOver K 𝔪
  let := algebraRayClassFieldOver K 𝔪
  have := isScalarTower_right_rayClassFieldOver K 𝔪
  let V : OpenSubgroup (AbsoluteGaloisGroup K) :=
    ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  have he : U.toSubgroup = F.fixingSubgroup :=
    toSubgroup_eq_fixingSubgroup_of_fixedField_eq hF
  have hV : V ≤ U := by
    change E.fixingSubgroup ≤ U.toSubgroup
    rw [he]
    exact fixingSubgroup_le (le_of_isScalarTower (E := F) (E' := E))
  refine ⟨V, ramKernel_le_fixingSubgroup_rayClassFieldOver S F 𝔪 (he ▸ hU) hm, hV, ?_⟩
  have hE : fixedField V.toSubgroup = E := InfiniteGalois.fixedField_fixingSubgroup E
  rintro a ⟨b, rfl⟩
  obtain ⟨c, rfl⟩ := (ideleClassLevelEquiv hE).surjective b
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective c
  rw [levelNorm_ideleClassLevelEquiv hV hF hE, AddEquiv.symm_apply_apply,
    ← range_ideleClassNormMap_rayClassFieldOver K 𝔪]
  exact ⟨x, rfl⟩

end SectionConjecture.Standard
