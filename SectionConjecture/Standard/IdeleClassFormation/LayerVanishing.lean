import SectionConjecture.Standard.IdeleClassFormation.OutsideDescent
import SectionConjecture.Standard.IdeleClassFormation.QuotientLayer

/-!
# Fixed points in the kernel at finite quotients

For U open in the Galois group unramified outside S and V open normal in U, the
fixed points under V in the limit kernel are the unit components away from S in
the top field E of the lifted layer. The quotient U/V acts through Gal(E/F), where
F is the ground field. Hence the finite-layer vanishing theorem applies.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Limits NumberField PartI IntermediateField TauCeti TauCeti.ClassFieldTheory
  QuotientLayer

variable {K : Type} [Field K] [NumberField K] (S : Finset ℕ)

local notation "Γ" => AbsoluteGaloisGroup K
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "q" => ContinuousMonoidHom.quotientMk Nₛ

variable (U : Subgroup (GalS K (SeparableClosure K) S))
  (hU : IsOpen (U : Set (GalS K (SeparableClosure K) S)))
  (V : OpenNormalSubgroup U)

local notation "D" => layer q U hU V
local notation "P" => FixedPoints.addSubgroup
  (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup V))
  (unitsOutsideLimit K S)

private theorem ramKernel_le_top : Nₛ ≤ (D).top.toSubgroup := by
  intro g hg
  exact ker_le_top q U hU V (MonoidHom.mem_ker.mpr (QuotientGroup.eq_one_iff g |>.mpr hg))

private theorem mem_fixedPoints_iff (x : unitsOutsideLimit K S) :
    x ∈ P ↔ ∀ g ∈ (D).top, (g : Γ ⧸ Nₛ) • x = x := by
  constructor
  · rintro h g ⟨u, hu, he⟩
    change q g • x = x
    rw [← show u.1 = q g from he]
    exact h ⟨u, hu⟩
  · intro h v
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.val.val
    change v.val.val • x = x
    exact (congrArg (fun u : GalS K (SeparableClosure K) S ↦ u • x) hg.symm).trans
      (h g ⟨v.val, v.property, hg.symm⟩)

variable (E : IntermediateField K (SeparableClosure K)) [NumberField E]

omit [NumberField E] in
private theorem ramKernel_le_layer (hE : fixedField (D).top.toSubgroup = E) :
    Nₛ ≤ E.fixingSubgroup := by
  rw [← toSubgroup_eq_fixingSubgroup_of_fixedField_eq hE]
  exact ramKernel_le_top S U hU V

private theorem mem_fixedPoints_iff_mem_range
    (hE : fixedField (D).top.toSubgroup = E) (x : unitsOutsideLimit K S) :
    x ∈ P ↔ x ∈ (unitsOutsideOf S E (ramKernel_le_layer S U hU V E hE)).range := by
  rw [mem_fixedPoints_iff S U hU, mem_range_unitsOutsideOf_iff]
  simp only [← toSubgroup_eq_fixingSubgroup_of_fixedField_eq hE]
  rfl

/-- The V-fixed part of the limit kernel is the finite kernel over E. -/
def unitsOutsideLayerEquiv (hE : fixedField (D).top.toSubgroup = E) :
    Additive (unitsOutsideAt S E) ≃+ P :=
  (AddMonoidHom.ofInjective (unitsOutsideOf_injective S E
    (ramKernel_le_layer S U hU V E hE))).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.ext fun x ↦
      (mem_fixedPoints_iff_mem_range S U hU V E hE x).symm))

open scoped AdeleGaloisAction in
/-- The identification intertwines the relative Galois action with that of U/V. -/
theorem unitsOutsideLayerEquiv_smul
    (hE : fixedField (D).top.toSubgroup = E)
    (F : IntermediateField K (SeparableClosure K)) [NumberField F] [Algebra F E]
    [IsScalarTower F E (SeparableClosure K)] (hF : fixedField (D).ground.toSubgroup = F)
    (g : (D).ground) (x : Additive (unitsOutsideAt S E)) :
    unitsOutsideLayerEquiv S U hU V E hE
        ((D).galEquivOfFixedField hF hE (QuotientGroup.mk g) • x) =
      (QuotientGroup.mk (groundHom q U hU g) : U ⧸ V.toSubgroup) •
        unitsOutsideLayerEquiv S U hU V E hE x :=
  Subtype.ext (unitsOutsideOf_smul S E (ramKernel_le_layer S U hU V E hE)
    (g : Γ) ((D).galEquivOfFixedField hF hE (QuotientGroup.mk g))
    ((D).coe_galEquivOfFixedField_mk_apply hF hE g) x)

private def cohomologyIsoOfRepresentatives
    {k : Type} [CommRing k]
    {G₁ G₂ T : Type} [Group G₁] [Group G₂] [Group T]
    {A : Rep k G₁} {B : Rep k G₂} (e : T ≃* G₁) (e' : T ≃* G₂)
    (f : A.V ≃ₗ[k] B.V) {X : Type} (π : X → T) (hπ : Function.Surjective π)
    (hf : ∀ g x, f (A.ρ (e (π g)) x) = B.ρ (e' (π g)) (f x)) (n : ℕ) :
    groupCohomology A n ≅ groupCohomology B n :=
  groupCohomology.mapIso (e.symm.trans e') f (fun σ ↦ by
    obtain ⟨s, rfl⟩ := e.surjective σ
    obtain ⟨g, rfl⟩ := hπ s
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact LinearMap.ext (hf g)) n

open scoped AdeleGaloisAction in
/-- The cohomology of V-fixed points for U/V agrees with the finite-layer cohomology. -/
def unitsOutsideLayerCohomologyIso (hE : fixedField (D).top.toSubgroup = E)
    (F : IntermediateField K (SeparableClosure K)) [NumberField F] [Algebra F E]
    [IsScalarTower F E (SeparableClosure K)] (hF : fixedField (D).ground.toSubgroup = F)
    (n : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction Gal(E/F) (unitsOutsideAt S E)) n ≅
      groupCohomology (Rep.ofDistribMulAction ℤ (U ⧸ V.toSubgroup) P) n :=
  cohomologyIsoOfRepresentatives ((D).galEquivOfFixedField hF hE)
    (galEquiv q U hU V QuotientGroup.mk_surjective)
    (unitsOutsideLayerEquiv S U hU V E hE).toIntLinearEquiv
    (fun g : (D).ground ↦ (QuotientGroup.mk g : (D).Gal)) QuotientGroup.mk_surjective
    (unitsOutsideLayerEquiv_smul S U hU V E hE F hF) n

include hU in
/-- Positive cohomology of the V-fixed kernel vanishes over U/V. -/
theorem isZero_groupCohomology_fixedPoints_unitsOutsideLimit (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (Rep.ofDistribMulAction ℤ (U ⧸ V.toSubgroup) P) n) := by
  let F := fixedField (D).ground.toSubgroup
  let M := fixedField (D).top.toSubgroup
  have hle : F ≤ M := fixedField_le (OpenSubgroup.toSubgroup_le.2 (D).top_le_ground)
  have : NumberField F := .of_module_finite K _
  have : NumberField M := .of_module_finite K _
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F M (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K F M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois F M := (D).isGalois_of_fixedField rfl rfl
  exact (isZero_groupCohomology_unitsOutsideAt S F M (ramKernel_le_layer S U hU V M rfl) n).of_iso
    (unitsOutsideLayerCohomologyIso S U hU V M rfl F rfl n).symm

end SectionConjecture.Standard
