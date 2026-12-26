import SectionConjecture.Standard.IdeleClassFormation.OutsideDescent
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.IdeleLocalization

/-!
# Extending S-idèles by one

Inside the restricted idèles, the idèles trivial at all finite components away
from S give a section of projection. To recognize support after taking the limit
we test every embedding into a separable closure of a completion.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField PartI TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields Semilocal
open scoped AdicCompletionExtension

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "Γ" => AbsoluteGaloisGroup K
local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "T" => placesAboveS K S
local notation "J" => ClassFieldTheory.IdeleCoeff K
local notation "B" => restrictedIdeles (S : Set ℕ) T
local notation "Jₛ" => FixedPoints.addSubgroup Nₛ (IdeleCoeff (SeparableClosure K) S)

/-- The idèles whose components at every finite place outside S are trivial. -/
def supportedIdeles : AddSubgroup J where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 K), v ∉ T →
    ∀ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ideleCoeffComponent τ x = 0}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun hx hy v hv τ ↦ by rw [map_add, hx v hv τ, hy v hv τ, add_zero]
  neg_mem' := fun hx v hv τ ↦ by rw [map_neg, hx v hv τ, neg_zero]

/-- Support over S is preserved by the absolute Galois action. -/
theorem smul_mem_supportedIdeles (g : Γ) {x : J} (h : x ∈ supportedIdeles K S) :
    g • x ∈ supportedIdeles K S := by
  intro v hv τ
  rw [← ideleCoeffComponent_comp]
  exact h v hv _

variable {K} (E : IntermediateField K (SeparableClosure K)) [NumberField E]

/-- The support condition in the direct limit is exactly the support condition
on the components of a representative in a finite layer. -/
theorem mem_supportedIdeles_iff (a : IdeleGroup (𝓞 E) E) :
    ideleCoeffOfIntermediateField K E (.ofMul a) ∈ supportedIdeles K S ↔
      ∀ w ∉ placesAboveS E S, a.val.2 w = 1 := by
  constructor
  · intro h w hw
    rw [← primesAbove_placesAboveS K S E, mem_primesAbove_iff] at hw
    obtain ⟨τ', τ, hτ⟩ := exists_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq
      (v := w.under (𝓞 K)) w
    have hx := hτ a
    rw [h _ hw τ] at hx
    exact τ'.injective ((congrArg Units.val hx.symm).trans (map_one τ').symm)
  · intro h v hv τ
    have hfin := (trivialOnPlaces_iff S K E Not a).mpr h v hv
    have he : finiteAdeleSemilocalHom E v a.val.2 = 1 := congrArg Units.val hfin
    apply Additive.toMul.injective
    apply Units.ext
    rw [toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField, he, map_one]
    rfl

variable (K)

private theorem supported_projection_zero (x : B) (hx : x.val.val ∈ supportedIdeles K S)
    (h : restrictedProjection K S x = 0) : x = 0 := by
  obtain ⟨E, _, _, _, a, _, ha⟩ := x.2
  change ideleCoeffOfIntermediateField K E (.ofMul a) = x.val.val at ha
  have hz : ideleProjection K S x.val.val = 0 := congrArg Subtype.val h
  rw [← ha, ideleProjection_of, projectIdeleAt_eq_zero_iff, adeleProjection_eq_one_iff] at hz
  rw [← ha, mem_supportedIdeles_iff] at hx
  have hone : a = 1 := by
    refine Units.ext (Prod.ext hz.1 ?_)
    ext w : 1
    by_cases hw : w ∈ placesAboveS E S
    · exact hz.2 w hw
    · exact hx w hw
  apply Subtype.ext
  apply Subtype.ext
  rw [← ha, hone]
  exact map_zero (ideleCoeffOfIntermediateField K E)

private theorem supported_lift_exists (x : Jₛ) :
    ∃ y : B, y.val.val ∈ supportedIdeles K S ∧ restrictedProjection K S y = x := by
  obtain ⟨y, hy, E, _, a, ha, hs⟩ := exists_restrictedProjection_lift K S x
  refine ⟨y, ?_, hy⟩
  rw [← ha, mem_supportedIdeles_iff]
  exact (trivialOnPlaces_iff S ℚ E Not a).mp hs

private theorem supported_lift_unique {x y : B} (hx : x.val.val ∈ supportedIdeles K S)
    (hy : y.val.val ∈ supportedIdeles K S) (h : restrictedProjection K S x =
      restrictedProjection K S y) : x = y :=
  sub_eq_zero.mp (supported_projection_zero K S (x - y) ((supportedIdeles K S).sub_mem hx hy)
    (by rw [map_sub, h, sub_self]))

private def liftAtS (x : Jₛ) : B := (supported_lift_exists K S x).choose

private theorem liftAtS_supported (x : Jₛ) : (liftAtS K S x).val.val ∈ supportedIdeles K S :=
  (supported_lift_exists K S x).choose_spec.1

private theorem liftAtS_proj (x : Jₛ) : restrictedProjection K S (liftAtS K S x) = x :=
  (supported_lift_exists K S x).choose_spec.2

/-- Extension by one at every finite place outside S as an equivariant section. -/
def extendIdelesS : Jₛ →+[G] B where
  toFun := liftAtS K S
  map_zero' := supported_lift_unique K S (liftAtS_supported K S 0) (zero_mem _)
    ((liftAtS_proj K S 0).trans (map_zero _).symm)
  map_add' x y := supported_lift_unique K S (liftAtS_supported K S (x + y))
    ((supportedIdeles K S).add_mem (liftAtS_supported K S x) (liftAtS_supported K S y))
    (by rw [map_add, liftAtS_proj, liftAtS_proj, liftAtS_proj])
  map_smul' g x := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    refine supported_lift_unique K S (liftAtS_supported K S _)
      (smul_mem_supportedIdeles K S σ (liftAtS_supported K S x)) ?_
    rw [map_smul, liftAtS_proj, liftAtS_proj]
    rfl

/-- Projection recovers the original S-idèle. -/
theorem restrictedProjection_extendIdelesS (x : Jₛ) :
    restrictedProjection K S (extendIdelesS K S x) = x :=
  liftAtS_proj K S x

/-- The section is trivial at every place outside S. -/
theorem extendIdelesS_supported (x : Jₛ) :
    (extendIdelesS K S x).val.val ∈ supportedIdeles K S :=
  liftAtS_supported K S x

end SectionConjecture.Standard
