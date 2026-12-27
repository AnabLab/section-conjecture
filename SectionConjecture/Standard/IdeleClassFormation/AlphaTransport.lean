import SectionConjecture.Standard.ClassFormation.Basic
import SectionConjecture.Standard.IdeleClassFormation.GroupEquivalence

/-!
# `α¹` under isomorphisms

Milne's map `α¹(U, M) : Ext¹_U(M, C) → Hom(Ext¹_U(ℤ, M), ℚ/ℤ)` does not change in an essential way
when the invariant maps are transported along an isomorphism of coefficient modules
(`bijective_alphaMap_transportInvariant`) or along an isomorphism of topological groups
(`bijective_alphaMap_changeGroupInvariant`): in both cases bijectivity carries over. These are the
two steps of the change of algebraic closure `closureInvariant`.
-/

noncomputable section

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Iso

variable {X Y : DiscreteMod G}

private theorem comp_mk₀_hom_inv {M : DiscreteMod G} (i : X ≅ Y) (n : ℕ) (x : Ext M X n) :
    (x.comp (Ext.mk₀ i.hom) (add_zero n)).comp (Ext.mk₀ i.inv) (add_zero n) = x := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, i.hom_inv_id, Ext.comp_mk₀_id]

/-- Composition with an isomorphism is bijective on Ext. -/
theorem bijective_comp_mk₀_inv {M : DiscreteMod G} (i : X ≅ Y) (n : ℕ) :
    Function.Bijective (fun x : Ext M Y n ↦ x.comp (Ext.mk₀ i.inv) (add_zero n)) :=
  ⟨(show Function.LeftInverse (fun x : Ext M X n ↦ x.comp (Ext.mk₀ i.hom) (add_zero n))
      (fun x : Ext M Y n ↦ x.comp (Ext.mk₀ i.inv) (add_zero n)) from
      comp_mk₀_hom_inv i.symm n).injective,
    (show Function.RightInverse (fun x : Ext M X n ↦ x.comp (Ext.mk₀ i.hom) (add_zero n))
      (fun x : Ext M Y n ↦ x.comp (Ext.mk₀ i.inv) (add_zero n)) from
      comp_mk₀_hom_inv i n).surjective⟩

/-- The coefficient map of an isomorphism is bijective on the cohomology of every subgroup. -/
theorem bijective_cohSubMap_iso_inv (i : X ≅ Y) (U : Subgroup G) (n : ℕ) :
    Function.Bijective (cohSubMap U i.inv n) :=
  bijective_comp_mk₀_inv ((res (subgroupIncl U)).mapIso i) n

/-- **`α¹` after transporting the invariant maps along an isomorphism `X ≅ Y`.** If `α¹(U, M)` is
bijective for the invariant maps of `Y`, it is bijective for the transported ones on `X`. -/
theorem bijective_alphaMap_transportInvariant (i : X ≅ Y)
    (inv : ∀ U : Subgroup G, cohSub U Y 2 →+ AddCircle (1 : ℚ)) (U : Subgroup G)
    (M : DiscreteMod U) (h : Function.Bijective (alphaMap (inv U) M 1 (by norm_num))) :
    Function.Bijective (alphaMap (transportInvariant i.inv inv U) M 1 (by norm_num)) := by
  let j := (res (subgroupIncl U)).mapIso i
  have hb := bijective_cohSubMap_iso_inv i U 2
  have key : (alphaMap (transportInvariant i.inv inv U) M 1 (by norm_num)) ∘
      (fun x : Ext M ((res (subgroupIncl U)).obj Y) 1 ↦ x.comp (Ext.mk₀ j.inv) (add_zero 1)) =
      alphaMap (inv U) M 1 (by norm_num) := by
    funext x
    refine AddMonoidHom.ext fun y ↦ ?_
    change transportInvariant i.inv inv U
      (y.comp (x.comp (Ext.mk₀ j.inv) (add_zero 1)) (Nat.sub_add_cancel (by norm_num))) =
        inv U (y.comp x (Nat.sub_add_cancel (by norm_num)))
    rw [← Ext.comp_assoc_of_third_deg_zero]
    exact transportInvariant_apply i.inv inv U hb _
  refine (Function.Bijective.of_comp_iff _ (bijective_comp_mk₀_inv j 1)).1 ?_
  rw [key]
  exact h

end Iso

section ChangeGroup

private theorem bijective_mapExactFunctor_res_id (f : G →ₜ* G) (hf : f = ContinuousMonoidHom.id G)
    (X Y : DiscreteMod G) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n ↦ x.mapExactFunctor (res f)) := by
  subst hf
  have h (x : Ext X Y n) : x.mapExactFunctor (res (ContinuousMonoidHom.id G)) = x :=
    Ext.id_mapExactFunctor x
  exact ⟨fun x y he ↦ (h x).symm.trans (he.trans (h y)), fun x ↦ ⟨x, h x⟩⟩

private theorem bijective_mapExactFunctor_res_comp (f : H →ₜ* G) (g : G →ₜ* H)
    (h : Function.LeftInverse f g) (X Y : DiscreteMod G) (n : ℕ) :
    Function.Bijective
      (fun x : Ext X Y n ↦ (x.mapExactFunctor (res f)).mapExactFunctor (res g)) := by
  have he : (fun x : Ext X Y n ↦ (x.mapExactFunctor (res f)).mapExactFunctor (res g)) =
      fun x ↦ x.mapExactFunctor (res (f.comp g)) :=
    funext fun x ↦ (Ext.comp_mapExactFunctor x (res f) (res g)).symm
  rw [he]
  exact bijective_mapExactFunctor_res_id (f.comp g) (ContinuousMonoidHom.ext fun a ↦ h a) X Y n

/-- Restriction along an isomorphism of topological groups is bijective on all Ext groups. -/
theorem bijective_mapExactFunctor_res_equiv (e : H ≃ₜ* G) (X Y : DiscreteMod G) (n : ℕ) :
    Function.Bijective (fun x : Ext X Y n ↦ x.mapExactFunctor (res (e : H →ₜ* G))) := by
  have h := bijective_mapExactFunctor_res_comp (e : H →ₜ* G) (e.symm : G →ₜ* H)
    e.apply_symm_apply X Y n
  have h' := bijective_mapExactFunctor_res_comp (e.symm : G →ₜ* H) (e : H →ₜ* G)
    e.symm_apply_apply ((res (e : H →ₜ* G)).obj X) ((res (e : H →ₜ* G)).obj Y) n
  let f := fun z : Ext ((res (e : H →ₜ* G)).obj X) ((res (e : H →ₜ* G)).obj Y) n ↦
    z.mapExactFunctor (res (e.symm : G →ₜ* H))
  refine ⟨fun _ _ hxy ↦ h.1 (congrArg f hxy), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2 (f y)
  exact ⟨x, h'.1 (congrArg (fun z ↦ z.mapExactFunctor (res (e : H →ₜ* G))) hx)⟩

private theorem bijective_precomp {A B : Type*} [AddCommGroup A] [AddCommGroup B] (R : A →+ B)
    (hR : Function.Bijective R) :
    Function.Bijective (fun χ : B →+ AddCircle (1 : ℚ) ↦ χ.comp R) := by
  refine ⟨fun χ χ' hχ ↦ AddMonoidHom.ext fun z ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hR.2 z
    exact DFunLike.congr_fun hχ w
  · refine ⟨ψ.comp (AddEquiv.ofBijective R hR).symm.toAddMonoidHom, AddMonoidHom.ext fun w ↦ ?_⟩
    exact congrArg ψ ((AddEquiv.ofBijective R hR).symm_apply_apply w)

variable (e : H ≃ₜ* G) (C : DiscreteMod G)

local notation "pre" => Subgroup.comap e.toMulEquiv.toMonoidHom

/-- **`α¹` after changing the group along an isomorphism `e : H ≃ G`.** If `α¹(e⁻¹U, ℤ/n)` is
bijective for the invariant maps of the restricted module, then `α¹(U, ℤ/n)` is bijective for the
invariant maps `changeGroupInvariant e C inv`. -/
theorem bijective_alphaMap_changeGroupInvariant
    (inv : ∀ U : Subgroup H, cohSub U ((res (e : H →ₜ* G)).obj C) 2 →+ AddCircle (1 : ℚ))
    (U : Subgroup G) (n : ℕ)
    (h : Function.Bijective (alphaMap (inv (pre U)) (trivialZMod (pre U) n) 1 (by norm_num))) :
    Function.Bijective
      (alphaMap (changeGroupInvariant e C inv U) (trivialZMod U n) 1 (by norm_num)) := by
  let s : pre U →ₜ* U := subgroupEquiv e U
  let Ψ : Ext (trivialZMod U n) ((res (subgroupIncl U)).obj C) 1 →
      Ext (trivialZMod (pre U) n) ((res (subgroupIncl (pre U))).obj ((res (e : H →ₜ* G)).obj C))
        1 :=
    fun x ↦ x.mapExactFunctor (res s)
  have hΨ : Function.Bijective Ψ :=
    bijective_mapExactFunctor_res_equiv (subgroupEquiv e U) _ _ 1
  let R : Ext (trivialZ U) (trivialZMod U n) (2 - 1) →+
      Ext (trivialZ (pre U)) (trivialZMod (pre U) n) (2 - 1) :=
    resExt s (trivialZMod U n) 1
  have hR : Function.Bijective R := bijective_resExt_equiv (subgroupEquiv e U) (trivialZMod U n) 1
  have key : ⇑(alphaMap (changeGroupInvariant e C inv U) (trivialZMod U n) 1 (by norm_num)) =
      (fun χ ↦ χ.comp R) ∘ (alphaMap (inv (pre U)) (trivialZMod (pre U) n) 1 (by norm_num)) ∘ Ψ := by
    funext x
    refine AddMonoidHom.ext fun y ↦ ?_
    change inv (pre U) (changeGroup e C U 2 (y.comp x (Nat.sub_add_cancel (by norm_num)))) =
      inv (pre U) ((R y).comp (Ψ x) (Nat.sub_add_cancel (by norm_num)))
    refine congrArg (inv (pre U)) ?_
    refine (resExt_apply s _ 2 _).trans ?_
    refine (Ext.mapExactFunctor_comp (F := res s) _ _ _).trans ?_
    change _ = (resExt s (trivialZMod U n) 1 y).comp (Ψ x) _
    rw [resExt_apply]
    rfl
  rw [key]
  exact (bijective_precomp R hR).comp (h.comp hΨ)

end ChangeGroup

end SectionConjecture.Standard.DiscreteMod
