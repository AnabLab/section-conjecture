import SectionConjecture.PartI.ArithmeticGroups
import Mathlib.FieldTheory.Galois.Infinite

/-!
# The geometric pro-p cover as an extension of function fields

We keep both fields inside the chosen algebraic closure, so that lifts of
arithmetic fundamental group elements act on them by restriction.
-/

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open IntermediateField

variable (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ)

private theorem closed_geometric : IsClosed ((res K F).ker : Set Gal(Ω F/F)) := by
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  exact isClosed_singleton.preimage (continuous_res K F)

/-- The map from the absolute geometric group to the unramified pro-`p` group. -/
def project : (res K F).ker →* GeomProP K F p :=
  (geomProPMk K F p).comp (((QuotientGroup.mk' (inertiaKernel K F)).comp
    (res K F).ker.subtype).codRestrict (pi1Res K F).ker (fun g ↦ g.property))

/-- Every geometric pro-`p` element has an absolute lift fixing the constants. -/
theorem project_surjective : Function.Surjective (project K F p) := by
  intro d
  obtain ⟨g, rfl⟩ := geomProPMk_surjective K F p d
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) g.val
  have hm : σ ∈ (res K F).ker := by
    change QuotientGroup.mk' (inertiaKernel K F) σ ∈ (pi1Res K F).ker
    rw [hσ]
    exact g.property
  exact ⟨⟨σ, hm⟩, congrArg (geomProPMk K F p) (Subtype.ext hσ)⟩

/-- The geometric projection is continuous in the Krull topology. -/
theorem continuous_project : Continuous (project K F p) :=
  (continuous_geomProPMk K F p).comp
    ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _)

/-- Conjugation on absolute lifts induces the arithmetic action on the geometric quotient. -/
theorem project_conj (σ : Gal(Ω F/F)) (g : (res K F).ker) :
    project K F p (MulAut.conjNormal σ g) =
      conjAut K F p (QuotientGroup.mk' (inertiaKernel K F) σ) (project K F p g) := by
  unfold project
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, conjAut_mk]
  apply congrArg (geomProPMk K F p)
  apply Subtype.ext
  rw [coe_conjGeom_apply]
  change QuotientGroup.mk' (inertiaKernel K F) (σ * g.val * σ⁻¹) = _
  rw [map_mul, map_mul, map_inv]
  rfl

/-- The subgroup cutting out the geometric tower in the absolute Galois group. -/
def towerKernel : Subgroup Gal(Ω F/F) :=
  (project K F p).ker.map (res K F).ker.subtype

/-- A lift fixing the constants fixes the tower precisely when its projection is trivial. -/
theorem mem_towerKernel (g : (res K F).ker) :
    g.val ∈ towerKernel K F p ↔ project K F p g = 1 := by
  constructor
  · rintro ⟨d, hd, he⟩
    exact (Subtype.ext he : d = g) ▸ hd
  · intro h
    exact ⟨g, h, rfl⟩

variable {K F} in
/-- The entire inertia kernel fixes the geometric tower. -/
theorem inertia_le_towerKernel (p : ℕ) :
    inertiaKernel K F ≤ towerKernel K F p := by
  intro τ hτ
  let g : (res K F).ker := ⟨τ, inertiaKernel_le_ker_res hτ⟩
  apply (mem_towerKernel K F p g).mpr
  change geomProPMk K F p ⟨(τ : Pi1 K F), g.2⟩ = 1
  have he : (⟨(τ : Pi1 K F), g.2⟩ : (pi1Res K F).ker) = 1 :=
    Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hτ)
  rw [he, map_one]

instance : (towerKernel K F p).Normal where
  conj_mem := by
    rintro _ ⟨g, hg, rfl⟩ σ
    apply (mem_towerKernel K F p (MulAut.conjNormal σ g)).mpr
    rw [project_conj, show project K F p g = 1 from hg, map_one]

/-- The subgroup defining the tower is closed in the absolute Galois group. -/
theorem closed_towerKernel : IsClosed (towerKernel K F p : Set Gal(Ω F/F)) :=
  (closed_geometric K F).isClosedMap_subtype_val _
    (show IsClosed ((project K F p).ker : Set (res K F).ker) from
      isClosed_singleton.preimage (continuous_project K F p))

/-- The compositum of the function field with the algebraic constants. -/
def base : IntermediateField F (Ω F) := fixedField (res K F).ker

/-- The maximal unramified geometric pro-`p` extension. -/
def cover : IntermediateField F (Ω F) := fixedField (towerKernel K F p)

/-- The tower contains the geometric base. -/
theorem base_le : base K F ≤ cover K F p :=
  fixedField_antitone (by rintro _ ⟨x, _, rfl⟩; exact x.property)

scoped instance : Algebra (base K F) (cover K F p) :=
  (inclusion (base_le K F p)).toAlgebra

scoped instance : IsScalarTower F (base K F) (cover K F p) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

scoped instance : IsScalarTower (base K F) (cover K F p) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The geometric base contains every algebraic constant. -/
theorem constants_mem (c : Kbar K F) : c.val ∈ base K F := by
  apply (mem_fixedField_iff _ _).mpr
  intro σ hσ
  rw [← res_apply_coe, show res K F σ = 1 from hσ]
  rfl

/-- Algebraic constants as elements of the geometric function field. -/
def constantMap : Kbar K F →+* base K F :=
  (algebraMap (Kbar K F) (Ω F)).codRestrict (base K F).toSubring (constants_mem K F)

scoped instance : Algebra (Kbar K F) (base K F) := (constantMap K F).toAlgebra

scoped instance : Algebra (Kbar K F) (cover K F p) :=
  ((algebraMap (base K F) (cover K F p)).comp (constantMap K F)).toAlgebra

scoped instance : IsScalarTower (Kbar K F) (base K F) (cover K F p) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

scoped instance : IsScalarTower (Kbar K F) (base K F) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

scoped instance : IsScalarTower (Kbar K F) (cover K F p) (Ω F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable [CharZero F]

/-- The subgroup fixing the geometric base is the kernel of restriction to constants. -/
theorem fixing_base : (base K F).fixingSubgroup = (res K F).ker :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, closed_geometric K F⟩

/-- Galois correspondence recovers the kernel defining the geometric tower. -/
theorem fixing_cover : (cover K F p).fixingSubgroup = towerKernel K F p :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_, closed_towerKernel K F p⟩

scoped instance : IsGalois F (cover K F p) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixing_cover]
  infer_instance

scoped instance : IsGalois (base K F) (cover K F p) :=
  IsGalois.tower_top_of_isGalois F _ _

end

end SectionConjecture.Standard.GeometricTower
