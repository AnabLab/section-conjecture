import SectionConjecture.Standard.ClassFormation.Shapiro
import TauCeti.Algebra.AddCircle

/-!
# Class formations over open subgroups

Restriction preserves the class formation axioms. Over the whole group we extract
vanishing in degree one, divisibility in degree two and the size of the relative
cohomology group for an open normal subgroup.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section

variable (H : Subgroup G) (U : Subgroup H)

private def flattenSub : U →ₜ* U.map H.subtype :=
  ⟨{ toFun := fun x ↦ ⟨x.val.val, x.val, x.prop, rfl⟩
     map_one' := rfl
     map_mul' := fun _ _ ↦ rfl },
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private def nestedSub : U.map H.subtype →ₜ* U := by
  have hh (x : U.map H.subtype) : x.val ∈ H := by
    obtain ⟨y, _, hy⟩ := x.prop
    exact hy ▸ y.prop
  have hu (x : U.map H.subtype) : (⟨x.val, hh x⟩ : H) ∈ U := by
    obtain ⟨y, hy, hx⟩ := x.prop
    exact (show y = ⟨x.val, hh x⟩ from Subtype.ext hx) ▸ hy
  exact ⟨{ toFun := fun x ↦ ⟨⟨x.val, hh x⟩, hu x⟩
           map_one' := rfl
           map_mul' := fun _ _ ↦ rfl },
    (continuous_subtype_val.subtype_mk hh).subtype_mk hu⟩

variable (C : DiscreteMod G)

/-- Identify the cohomology of a subgroup of a subgroup with the cohomology
of its image in the ambient group. -/
noncomputable def cohNestedEquiv (n : ℕ) :
    cohSub U ((res (subgroupIncl H)).obj C) n ≃+ cohSub (U.map H.subtype) C n :=
  AddEquiv.ofBijective
    (resExt (nestedSub H U) ((res (subgroupIncl U)).obj ((res (subgroupIncl H)).obj C)) n) (by
      let D := (res (subgroupIncl U)).obj ((res (subgroupIncl H)).obj C)
      let E := (res (subgroupIncl (U.map H.subtype))).obj C
      let f := resExt (nestedSub H U) D n
      let g := resExt (flattenSub H U) E n
      have left (x : Ext (trivialZ U) D n) : g (f x) = x :=
        (resExt_comp_apply (nestedSub H U) (flattenSub H U) D n x).trans
          ((resExt_apply _ D n x).trans (Ext.id_mapExactFunctor x))
      have right (x : Ext (trivialZ (U.map H.subtype)) E n) : f (g x) = x :=
        (resExt_comp_apply (flattenSub H U) (nestedSub H U) E n x).trans
          ((resExt_apply _ E n x).trans (Ext.id_mapExactFunctor x))
      exact ⟨(show Function.LeftInverse g f from left).injective,
        (show Function.RightInverse g f from right).surjective⟩)

/-- The identification with the image respects restriction to smaller subgroups. -/
theorem cohNestedEquiv_res {V : Subgroup H} (h : V ≤ U) (n : ℕ)
    (x : cohSub U ((res (subgroupIncl H)).obj C) n) :
    cohNestedEquiv H V C n (resSub h _ n x) =
      resSub (Subgroup.map_mono (f := H.subtype) h) C n (cohNestedEquiv H U C n x) := by
  let D := (res (subgroupIncl U)).obj ((res (subgroupIncl H)).obj C)
  exact (resExt_comp_apply (subgroupInclusion h) (nestedSub H V) D n x).trans
    (resExt_comp_apply (nestedSub H U)
      (subgroupInclusion (Subgroup.map_mono (f := H.subtype) h)) D n x).symm

end

/-- A class formation restricts to any open subgroup, using the invariants of
its subgroups viewed in the original group (Milne, ADT I, §1). -/
theorem IsPClassFormation.res_open {p : ℕ} {C : DiscreteMod G}
    {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}
    (h : IsPClassFormation p C inv) (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    IsPClassFormation p ((res (subgroupIncl H)).obj C)
      (fun U ↦ (inv (U.map H.subtype)).comp (cohNestedEquiv H U C 2).toAddMonoidHom) := by
  have hopen (U : Subgroup H) (hu : IsOpen (U : Set H)) :
      IsOpen (U.map H.subtype : Set G) := ho.isOpenMap_subtype_val _ hu
  have index (U V : Subgroup H) :
      (V.map H.subtype).relIndex (U.map H.subtype) = V.relIndex U :=
    Subgroup.relIndex_map_map_of_injective V U H.subtype_injective
  constructor
  · intro U hu
    have := h.subsingleton_one _ (hopen U hu)
    exact (cohNestedEquiv H U C 1).injective.subsingleton
  · intro U hu
    exact (h.inv_injective _ (hopen U hu)).comp (cohNestedEquiv H U C 2).injective
  · intro U V hv hle x
    change inv _ (cohNestedEquiv H V C 2 _) = V.relIndex U • inv _ (cohNestedEquiv H U C 2 x)
    rw [cohNestedEquiv_res, h.inv_resSub _ _ (hopen V hv), index]
  · intro U V hv hle hnorm a ha
    have hm : V.map H.subtype ≤ U.map H.subtype := Subgroup.map_mono hle
    have hn : ((V.map H.subtype).subgroupOf (U.map H.subtype)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff hm]
      rintro _ _ ⟨v, hV, rfl⟩ ⟨u, hU, rfl⟩
      exact ⟨u * v * u⁻¹, (Subgroup.normal_subgroupOf_iff hle).mp hnorm v u hV hU, rfl⟩
    obtain ⟨y, hy, ha'⟩ := h.inv_ker_resSub _ _ (hopen V hv) hm hn a (by rwa [index])
    obtain ⟨x, rfl⟩ := (cohNestedEquiv H U C 2).surjective y
    refine ⟨x, (cohNestedEquiv H V C 2).injective ?_, ha'⟩
    rw [cohNestedEquiv_res, hy, map_zero]
  · intro U hu a ha
    obtain ⟨y, hy⟩ := h.inv_surjective_pPrimary _ (hopen U hu) a ha
    obtain ⟨x, rfl⟩ := (cohNestedEquiv H U C 2).surjective y
    exact ⟨x, hy⟩

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

set_option maxHeartbeats 400000 in
/-- The invariant map identifies the kernel of restriction to an open normal subgroup
with the cyclic group of order the relative index. The isomorphism sends one to the
class of invariant the reciprocal of the index (Milne, *Arithmetic Duality Theorems*,
I.1.1 and condition (a) on p. 25). -/
theorem IsPClassFormation.exists_zmodEquiv_ker_resSub (h : IsPClassFormation p C inv)
    (U V : Subgroup G) (hV : IsOpen (V : Set G)) (hle : V ≤ U) [(V.subgroupOf U).Normal] :
    ∃ e : ZMod (V.relIndex U) ≃+ (resSub hle C 2).ker,
      inv U (e 1).val = ((1 / (V.relIndex U : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
  let f : (resSub hle C 2).ker →+ AddCircle (1 : ℚ) :=
    (inv U).comp (resSub hle C 2).ker.subtype
  have hf : Function.Injective f :=
    (h.inv_injective U (Subgroup.isOpen_mono hle hV)).comp Subtype.val_injective
  have hr : Set.range f =
      (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (V.relIndex U : ℤ) : Set (AddCircle (1 : ℚ))) := by
    ext a
    change (∃ x, f x = a) ↔ a ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (V.relIndex U : ℤ)
    rw [AddSubgroup.torsionBy.nsmul_iff]
    constructor
    · rintro ⟨x, rfl⟩
      change V.relIndex U • inv U x.val = 0
      have hx : resSub hle C 2 x.val = 0 := x.prop
      rw [← h.inv_resSub U V hV hle, hx, map_zero]
    · intro ha
      obtain ⟨x, hx, hxa⟩ := h.inv_ker_resSub U V hV hle inferInstance a ha
      exact ⟨⟨x, hx⟩, hxa⟩
  let : Finite (G ⧸ V) := V.quotient_finite_of_isOpen hV
  let : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn : 0 < V.relIndex U := Nat.pos_of_ne_zero (V.subgroupOf U).index_ne_zero_of_finite
  obtain ⟨x, hx, _⟩ := AddCircle.existsUnique_apply_eq_coe_period_div (1 : ℚ) hf hr
  let e := AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy (1 : ℚ) hn hf hr hx
  have he : e 1 = x := AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy_apply_one _ hn hf hr hx
  exact ⟨e, (congrArg f he).trans hx⟩

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : ℕ} {C : DiscreteMod G} {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

omit [CompactSpace G] in
private theorem top_res {U : Subgroup G} (x : Ext (trivialZ G) C 2) :
    resSub (show U ≤ ⊤ from le_top) C 2
      (resExt (subgroupIncl (⊤ : Subgroup G)) C 2 x) = resExt (subgroupIncl U) C 2 x :=
  resExt_comp_apply (subgroupIncl (⊤ : Subgroup G)) (subgroupInclusion le_top) C 2 x

omit [CompactSpace G] in
private noncomputable def kerResTopEquiv (U : Subgroup G) :
    (resExt (subgroupIncl U) C 2).ker ≃+ (resSub (show U ≤ ⊤ from le_top) C 2).ker := by
  let e := AddEquiv.ofBijective _ (bijective_resExt_top C 2)
  let f : (resExt (subgroupIncl U) C 2).ker →+
      (resSub (show U ≤ ⊤ from le_top) C 2).ker :=
    AddMonoidHom.mk' (fun x ↦ ⟨e x.val, (top_res (U := U) x.val).trans x.prop⟩)
      fun x y ↦ Subtype.ext (map_add e x.val y.val)
  apply AddEquiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (e.injective (congrArg Subtype.val he))
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := e.surjective x
    exact ⟨⟨z, (top_res (U := U) z).symm.trans hx⟩, rfl⟩

omit [CompactSpace G] in
/-- The first cohomology of the entire group vanishes. -/
theorem IsPClassFormation.subsingleton_first (h : IsPClassFormation p C inv) :
    Subsingleton (Ext (trivialZ G) C 1) := by
  have := h.subsingleton_one ⊤ (by simp)
  exact (bijective_resExt_top C 1).1.subsingleton

omit [CompactSpace G] in
/-- Multiplication by the class formation prime is surjective in degree two. -/
theorem IsPClassFormation.divisible_second (h : IsPClassFormation p C inv) (hp : p.Prime) :
    Function.Surjective fun x : Ext (trivialZ G) C 2 ↦ p • x := by
  intro x
  let e := AddEquiv.ofBijective _ (bijective_resExt_top C 2)
  obtain ⟨y, hy⟩ := h.surjective_nsmul hp ⊤ (by simp) (e x)
  obtain ⟨z, rfl⟩ := e.surjective y
  exact ⟨z, e.injective ((map_nsmul e _ _).trans hy)⟩

/-- The kernel of restriction to an open normal subgroup is cyclic of order its index. -/
theorem IsPClassFormation.zmod_ker_resExt (h : IsPClassFormation p C inv)
    (U : OpenNormalSubgroup G) :
    Nonempty (ZMod U.toSubgroup.index ≃+ (resExt (subgroupIncl U.toSubgroup) C 2).ker) := by
  let V := U.toSubgroup
  have : (V.subgroupOf ⊤).Normal := U.isNormal'.subgroupOf _
  obtain ⟨e, _⟩ := h.exists_zmodEquiv_ker_resSub ⊤ V U.toOpenSubgroup.isOpen le_top
  rw [Subgroup.relIndex_top_right] at e
  exact ⟨e.trans (kerResTopEquiv V).symm⟩

end SectionConjecture.Standard.DiscreteMod
