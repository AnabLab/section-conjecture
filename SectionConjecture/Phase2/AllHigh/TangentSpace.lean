import SectionConjecture.PartI.CyclicDim
import SectionConjecture.Phase2.AllHigh.ChartMinor
import SectionConjecture.Phase2.AllHigh.IntersectionMinor
import SectionConjecture.Phase2.AllHigh.TranslatedDifferential
import SectionConjecture.Phase2.AllHigh.LocalEquation
import SectionConjecture.Phase2.HighProjection.Differential

/-! # Tangent spaces from local equations and specialization of intersection dimensions -/

set_option autoImplicit false

open SAV CategoryTheory AlgebraicGeometry
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k}

/-- The complex tangent space of the reduced closed subset `Z` at the rational point `z`, moved to
the origin by the translation `p ↦ p - z`. It consists of the tangent vectors of `G` at the origin
which kill every function that is regular near the origin and vanishes on `Z - z` there. A regular
function `s` vanishes at `p` if its germ `s p` is not a unit of the local ring. -/
def tangentSpaceAt (Z : Set G.sch.left) (z : G.Point k) : Submodule ℂ (LieC G) where
  carrier := {v | ∀ s : G.sch.left.Raw,
    (∀ᶠ p in 𝓝 (image (0 : G.Point k)),
      G.sch.left.RegAt p s ∧ (p ∈ (shift z).left '' Z → ¬ IsUnit (s p))) → v.raw s = 0}
  zero_mem' s _ := Scheme.Hom.Tangent.zero_raw s
  add_mem' {v w} hv hw s hs := by
    rw [Scheme.Hom.Tangent.add_raw, hv s hs, hw s hs, add_zero]
  smul_mem' c v hv s hs := by
    rw [Scheme.Hom.Tangent.smul_raw, hv s hs, mul_zero]

/-- A larger set has the larger tangent space. -/
theorem tangentSpaceAt_mono {Z Z' : Set G.sch.left} (h : Z ⊆ Z') (z : G.Point k) :
    tangentSpaceAt Z z ≤ tangentSpaceAt Z' z := fun _ hv s hs =>
  hv s (hs.mono fun _ hp => ⟨hp.1, fun hpZ => hp.2 (Set.image_mono h hpZ)⟩)

/-- The rational point `z` is a smooth point of the reduced irreducible closed subset `Z`: it lies
on `Z`, and the tangent space there has the dimension of `Z`. -/
def IsSmoothPoint (Z : Set G.sch.left) (z : G.Point k) : Prop :=
  image z ∈ Z ∧ (Module.finrank ℂ (tangentSpaceAt Z z) : WithBot ℕ∞) = topologicalKrullDim Z

end

open Module

section TangentTests

variable {A : AbVar ℂ}

/-- Differentiate a fixed local function at a varying point using translation. -/
private noncomputable def translatedTest (x : A.Point ℂ) (t : A.sch.left.Raw) : LieC A →ₗ[ℂ] ℂ where
  toFun v := v.raw ((shift (-x)).left.rawMap t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem LocalEquation.kills {Z : Set A.sch.left} {x : A.Point ℂ} {t : A.sch.left.Raw}
    (ht : LocalEquation A.sch.left Z (image x) t) (v : LieC A) (hv : v ∈ tangentSpaceAt Z x) :
    translatedTest x t v = 0 := by
  apply hv ((shift (-x)).left.rawMap t)
  refine ht.pull (shift (-x)).left (by rw [shift_image, zero_sub, neg_neg]) ?_
  rintro _ ⟨y, hy, rfl⟩
  rwa [shift_shift_neg_apply]

/-- At each point, local equations on the original variety already test membership
in the translated tangent space. -/
private theorem mem_tangent_iff (Z : Set A.sch.left) (x : A.Point ℂ) (v : LieC A) :
    v ∈ tangentSpaceAt Z x ↔
      ∀ t : {t : A.sch.left.Raw // LocalEquation A.sch.left Z (image x) t}, translatedTest x t.val v = 0 := by
  refine ⟨fun hv t => t.property.kills v hv, fun h s hs => ?_⟩
  have he : LocalEquation A.sch.left ((shift x).left '' Z) (image (0 : A.Point ℂ)) s := hs
  have hf : LocalEquation A.sch.left Z (image x) ((shift x).left.rawMap s) :=
    he.pull (shift x).left (by rw [shift_image, sub_self]) (Set.mapsTo_image _ _)
  have hc : (shift (-x)).left ≫ (shift x).left = 𝟙 A.sch.left := by
    have hu := shift_comp_shift_neg (-x)
    rw [neg_neg] at hu
    exact congrArg Over.Hom.left hu
  have hd := h ⟨_, hf⟩
  change v.raw ((shift (-x)).left.rawMap ((shift x).left.rawMap s)) = 0 at hd
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hc, Scheme.Hom.id_rawMap,
    RingHom.id_apply] at hd
  exact hd

end TangentTests

/-- For any fixed subspace, the dimension of its intersection with the tangent space cannot
increase near a given point. This is the rank specialization step of §3, `lem:ax-product`
(`03-tangent.tex`, lines 218–222). A nonzero minor of finitely many local equations tested
on fixed directions in the Lie algebra stays nonzero on an affine neighbourhood. -/
theorem exists_open_tangent_intersection {A : AbVar ℂ} {Z : Set A.sch.left}
    {z : A.Point ℂ} (hz : image z ∈ Z) (W : Submodule ℂ (LieC A)) :
    ∃ U : Set Z, IsOpen U ∧ (⟨image z, hz⟩ : Z) ∈ U ∧
      ∀ (x : A.Point ℂ) (hx : image x ∈ Z), (⟨image x, hx⟩ : Z) ∈ U →
        finrank ℂ (tangentSpaceAt Z x ⊓ W : Submodule ℂ (LieC A)) ≤
          finrank ℂ (tangentSpaceAt Z z ⊓ W : Submodule ℂ (LieC A)) := by
  classical
  obtain ⟨C, f, rfl⟩ := exists_chart z
  let z := C.point f
  let ι := {t : A.sch.left.Raw // LocalEquation A.sch.left Z (image z) t}
  obtain ⟨n, u, v, hdet, test⟩ := exists_intersection_minor (tangentSpaceAt Z z) W
    (fun t : ι => translatedTest z t.val) (mem_tangent_iff Z z)
  let d (x : A.Point ℂ) (i j : Fin n) := translatedTest x (u i).val (v j)
  have he (i : Fin n) : LocalEquation A.sch.left Z (image z) (u i).val := (u i).property
  choose b hb hread using fun i j : Fin n =>
    C.exists_regAt_translated_raw f (v j) (u i).val (Filter.Eventually.self_of_nhds (he i)).1
  obtain ⟨U, ho, hu, hd⟩ :=
    exists_open_chart_det C f b d hb (fun e i j => hread i j e) hdet
  have hnear : ∀ᶠ p in 𝓝 (image z), ∀ i, LocalEquation A.sch.left Z p (u i).val :=
    Filter.eventually_all.mpr fun i => eventually_eventually_nhds.mpr (he i)
  obtain ⟨V, hv, hV, hzV⟩ := mem_nhds_iff.mp hnear
  refine ⟨Subtype.val ⁻¹' (U ∩ V), (ho.inter hV).preimage continuous_subtype_val,
    ⟨hu, hzV⟩, fun x _ hx => ?_⟩
  apply test (tangentSpaceAt Z x) (fun i => translatedTest x (u i).val) _ (hd x hx.1)
  exact fun i w hw => (hv hx.2 i).kills w hw

end SectionConjecture.Phase2.AllHigh
