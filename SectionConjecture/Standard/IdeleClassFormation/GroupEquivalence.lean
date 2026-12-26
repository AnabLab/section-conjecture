import SectionConjecture.Standard.IdeleClassFormation.CohomologyComparison

/-!
# Class formations under a change of Galois group

Restriction along an isomorphism of topological groups identifies the Ext
groups for corresponding subgroups, compatibly with further restriction.
This lets us transport the invariant under a change of algebraic closure.
-/

noncomputable section

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem bijective_resExt_id (f : G →ₜ* G) (hf : f = ContinuousMonoidHom.id G)
    (C : DiscreteMod G) (n : ℕ) : Function.Bijective (resExt f C n) := by
  subst f
  have h (x : Ext (trivialZ G) C n) : resExt (ContinuousMonoidHom.id G) C n x = x :=
    (resExt_apply _ C n x).trans (Ext.id_mapExactFunctor x)
  exact ⟨fun x y he ↦ (h x).symm.trans (he.trans (h y)), fun x ↦ ⟨x, h x⟩⟩

private theorem bijective_resExt_comp (f : H →ₜ* G) (g : G →ₜ* H)
    (h : Function.LeftInverse f g) (C : DiscreteMod G) (n : ℕ) :
    Function.Bijective (fun x ↦ resExt g ((res f).obj C) n (resExt f C n x)) := by
  simp only [resExt_comp_apply]
  exact bijective_resExt_id (f.comp g) (ContinuousMonoidHom.ext (fun a ↦ h a)) C n

/-- Restriction by an isomorphism induces an isomorphism in each degree. -/
theorem bijective_resExt_equiv (e : H ≃ₜ* G) (C : DiscreteMod G) (n : ℕ) :
    Function.Bijective (resExt (e : H →ₜ* G) C n) := by
  have h := bijective_resExt_comp (e : H →ₜ* G) (e.symm : G →ₜ* H) e.apply_symm_apply C n
  have h' := bijective_resExt_comp (e.symm : G →ₜ* H) (e : H →ₜ* G) e.symm_apply_apply
    ((res (e : H →ₜ* G)).obj C) n
  let f := resExt (e.symm : G →ₜ* H) ((res (e : H →ₜ* G)).obj C) n
  refine ⟨fun _ _ hxy ↦ h.1 (congrArg f hxy), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 (f y)
  exact ⟨x, h'.1 (congrArg (resExt (e : H →ₜ* G) _ n) hx)⟩

variable (e : H ≃ₜ* G) (C : DiscreteMod G)

local notation "pre" => Subgroup.comap e.toMulEquiv.toMonoidHom

/-- A subgroup and its preimage under an isomorphism. -/
def subgroupEquiv (U : Subgroup G) : pre U ≃ₜ* U where
  toFun x := ⟨e x, x.2⟩
  invFun y := ⟨e.symm y, show e (e.symm y) ∈ U by rw [e.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Restriction to the corresponding subgroup with the transported coefficients. -/
def changeGroup (U : Subgroup G) (n : ℕ) :
    cohSub U C n →+ cohSub (pre U) ((res (e : H →ₜ* G)).obj C) n :=
  resExt (subgroupEquiv e U : (pre U) →ₜ* U) ((res (subgroupIncl U)).obj C) n

/-- The change of group is bijective for every subgroup. -/
theorem bijective_changeGroup (U : Subgroup G) (n : ℕ) :
    Function.Bijective (changeGroup e C U n) :=
  bijective_resExt_equiv (subgroupEquiv e U) ((res (subgroupIncl U)).obj C) n

local notation "φ" => (e : H →ₜ* G)
local notation "D" => Functor.obj (res φ) C

/-- Changing group commutes with restricting to a smaller subgroup. -/
theorem changeGroup_resSub {U V : Subgroup G} (h : V ≤ U) (n : ℕ) (x : cohSub U C n) :
    changeGroup e C V n (resSub h C n x) =
      resSub (Subgroup.comap_mono h) D n (changeGroup e C U n x) :=
  (resExt_comp_apply (subgroupInclusion h) (subgroupEquiv e V : (pre V) →ₜ* V)
    ((res (subgroupIncl U)).obj C) n x).trans
    (resExt_comp_apply (subgroupEquiv e U : (pre U) →ₜ* U)
      (subgroupInclusion (show pre V ≤ pre U from Subgroup.comap_mono h))
      ((res (subgroupIncl U)).obj C) n x).symm

variable (inv : ∀ U : Subgroup H, cohSub U ((res (e : H →ₜ* G)).obj C) 2 →+ AddCircle (1 : ℚ))

/-- The family of invariant maps read through an isomorphism. -/
def changeGroupInvariant (U : Subgroup G) : cohSub U C 2 →+ AddCircle (1 : ℚ) :=
  (inv (pre U)).comp (changeGroup e C U 2)

/-- The top invariant after changing group is evaluation on the restricted class. -/
theorem invTop_changeGroupInvariant (x : Ext (trivialZ G) C 2) :
    invTop (changeGroupInvariant e C inv) x = invTop inv (resExt φ C 2 x) := by
  refine congrArg (inv (pre ⊤)) ?_
  exact (resExt_comp_apply (subgroupIncl ⊤)
    (subgroupEquiv e ⊤ : (pre ⊤) →ₜ* (⊤ : Subgroup G)) C 2 x).trans
    (resExt_comp_apply φ (subgroupIncl ⊤) C 2 x).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem pre_relIndex (U V : Subgroup G) : (pre V).relIndex (pre U) = V.relIndex U := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective e.surjective]

/-- An isomorphism of topological groups preserves the p-class formation conditions. -/
theorem isPClassFormation_changeGroup {p : ℕ} (hi : IsPClassFormation p D inv) :
    IsPClassFormation p C (changeGroupInvariant e C inv) where
  subsingleton_one U hU :=
    have := hi.subsingleton_one (pre U) (hU.preimage e.continuous)
    (bijective_changeGroup e C U 1).injective.subsingleton
  inv_injective U hU :=
    (hi.inv_injective (pre U) (hU.preimage e.continuous)).comp
      (bijective_changeGroup e C U 2).injective
  inv_resSub U V hV h x := by
    simp only [changeGroupInvariant, AddMonoidHom.comp_apply, changeGroup_resSub]
    rw [hi.inv_resSub (pre U) (pre V) (hV.preimage e.continuous), pre_relIndex]
  inv_ker_resSub U V hV h hn a ha := by
    have hn' : ((pre V).subgroupOf (pre U)).Normal :=
      hn.comap (subgroupEquiv e U).toMulEquiv.toMonoidHom
    obtain ⟨y, hy, hya⟩ := hi.inv_ker_resSub (pre U) (pre V) (hV.preimage e.continuous)
      (Subgroup.comap_mono h) hn' a (by rwa [pre_relIndex])
    obtain ⟨x, rfl⟩ := (bijective_changeGroup e C U 2).surjective y
    refine ⟨x, (bijective_changeGroup e C V 2).injective ?_, hya⟩
    rw [changeGroup_resSub, hy, map_zero]
  inv_surjective_pPrimary U hU a ha := by
    obtain ⟨y, hy⟩ := hi.inv_surjective_pPrimary (pre U) (hU.preimage e.continuous) a ha
    obtain ⟨x, rfl⟩ := (bijective_changeGroup e C U 2).surjective y
    exact ⟨x, hy⟩

end SectionConjecture.Standard.DiscreteMod
