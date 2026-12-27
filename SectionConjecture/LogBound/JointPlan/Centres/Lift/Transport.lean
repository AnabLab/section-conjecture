import SectionConjecture.LogBound.JointPlan.Centres.Lift.Jets
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Transport of augmented finite-dimensional spaces -/

namespace SectionConjecture.LogBound.JointPlan.Centres

open Module

noncomputable section

private theorem exists_equiv_map_submodule
    {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Submodule ℂ U) (B : Submodule ℂ V)
    (hd : finrank ℂ U = finrank ℂ V) (hr : finrank ℂ A = finrank ℂ B) :
    ∃ e : U ≃ₗ[ℂ] V, A.map e.toLinearMap = B := by
  let e := LinearEquiv.ofFinrankEq U V hd
  let b := Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective B
  let a := (LinearEquiv.ofFinrankEq A B hr).trans b
  obtain ⟨q, hq⟩ := Submodule.exists_linearEquiv_restrict_eq a
  have hm : A.map q.toLinearMap = B.map e.symm.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hq (⟨y, hy⟩ : A) ▸ (a ⟨y, hy⟩).property)
    · intro hx
      obtain ⟨y, hy⟩ := a.surjective ⟨x, hx⟩
      exact ⟨y, y.property, (hq y).symm.trans (congrArg Subtype.val hy)⟩
  refine ⟨q.trans e, ?_⟩
  change A.map (e.toLinearMap ∘ₗ q.toLinearMap) = B
  rw [Submodule.map_comp, hm, ← Submodule.map_comp, e.comp_symm, Submodule.map_id]

private theorem exists_augmentation_coordinates
    {U : Type} [AddCommGroup U] [Module ℂ U] (f : U →ₗ[ℂ] ℂ) (u : U) (hu : f u = 1) :
    ∃ e : U ≃ₗ[ℂ] (LinearMap.ker f × ℂ),
      e u = (0, 1) ∧ (∀ x, (e x).2 = f x) ∧ (∀ x : LinearMap.ker f, e x = (x, 0)) := by
  let l : ℂ →ₗ[ℂ] U := LinearMap.toSpanSingleton ℂ U u
  have hl : f ∘ₗ l = LinearMap.id := by
    apply LinearMap.ext
    intro z
    simp [l, hu]
  let a := (LinearMap.exact_subtype_ker_map f).splitSurjectiveEquiv
    (Submodule.injective_subtype f.ker)
  let e := a ⟨l, hl⟩
  have he := congrArg Subtype.val (a.symm_apply_apply ⟨l, hl⟩)
  change e.val.symm.toLinearMap ∘ₗ LinearMap.inr ℂ (LinearMap.ker f) ℂ = l at he
  refine ⟨e.val, ?_, ?_, ?_⟩
  · have he' : e.val.symm (0, 1) = u := by
      simpa [l] using LinearMap.congr_fun he (1 : ℂ)
    exact (e.val.symm_apply_eq.mp he').symm
  · intro x
    exact (LinearMap.congr_fun e.property.2 x).symm
  · intro x
    exact (congrArg e.val (LinearMap.congr_fun e.property.1 x)).trans
      (e.val.apply_symm_apply (x, 0))

/-- Equal-dimensional augmented vector spaces with chosen lifts of one and
equal-dimensional subspaces in their augmentation kernels have an equivalence
respecting all three pieces of data. -/
theorem exists_equiv_augmented
    {U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) (u : U) (v : V)
    (hu : f u = 1) (hv : g v = 1) (A : Submodule ℂ U) (B : Submodule ℂ V)
    (hA : A ≤ LinearMap.ker f) (hB : B ≤ LinearMap.ker g)
    (hd : finrank ℂ U = finrank ℂ V) (hr : finrank ℂ A = finrank ℂ B) :
    ∃ e : U ≃ₗ[ℂ] V, e u = v ∧ (∀ x, g (e x) = f x) ∧ A.map e.toLinearMap = B := by
  obtain ⟨ef, hfu, hfs, hfk⟩ := exists_augmentation_coordinates f u hu
  obtain ⟨eg, hgv, hgs, hgk⟩ := exists_augmentation_coordinates g v hv
  have hdimKer : finrank ℂ (LinearMap.ker f) = finrank ℂ (LinearMap.ker g) := by
    have hf' := ef.finrank_eq
    have hg' := eg.finrank_eq
    rw [finrank_prod] at hf' hg'
    omega
  let AK := A.comap (LinearMap.ker f).subtype
  let BK := B.comap (LinearMap.ker g).subtype
  have hdimSub : finrank ℂ AK = finrank ℂ BK :=
    (Submodule.comapSubtypeEquivOfLe hA).finrank_eq.trans
      (hr.trans (Submodule.comapSubtypeEquivOfLe hB).finrank_eq.symm)
  obtain ⟨ek, hk⟩ := exists_equiv_map_submodule AK BK hdimKer hdimSub
  let e := ef.trans ((ek.prodCongr (LinearEquiv.refl ℂ ℂ)).trans eg.symm)
  have he (x : U) : eg (e x) = (ek (ef x).1, (ef x).2) := by
    simp [e]
  refine ⟨e, eg.injective (by rw [he, hfu, hgv]; simp), ?_, ?_⟩
  · intro x
    exact (hgs (e x)).symm.trans ((congrArg Prod.snd (he x)).trans (hfs x))
  · have hc : e.toLinearMap ∘ₗ (LinearMap.ker f).subtype =
        (LinearMap.ker g).subtype ∘ₗ ek.toLinearMap := by
      apply LinearMap.ext
      intro x
      apply eg.injective
      change eg (e x) = eg (ek x)
      rw [he, hfk, hgk]
    have hma : AK.map (LinearMap.ker f).subtype = A := by
      change (A.comap f.ker.subtype).map f.ker.subtype = A
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hA]
    have hmb : BK.map (LinearMap.ker g).subtype = B := by
      change (B.comap g.ker.subtype).map g.ker.subtype = B
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hB]
    calc
      A.map e.toLinearMap = (AK.map (LinearMap.ker f).subtype).map e.toLinearMap := by rw [hma]
      _ = (AK.map ek.toLinearMap).map (LinearMap.ker g).subtype := by
        simp only [← Submodule.map_comp, hc]
      _ = B := by rw [hk, hmb]

section

variable {U T : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]

private theorem finrank_range_prod_of_unit [FiniteDimensional ℂ U]
    (f : U →ₗ[ℂ] ℂ) (A : U →ₗ[ℂ] T)
    (u : U) (hu : f u = 1) (ha : A u = 0) :
    finrank ℂ (LinearMap.range (f.prod A)) = 1 + finrank ℂ (LinearMap.range A) := by
  have hsup : LinearMap.ker f ⊔ LinearMap.ker A = ⊤ := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_sup.mpr ?_
    exact ⟨x - f x • u, by simp [hu], f x • u, by simp [ha], sub_add_cancel _ _⟩
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun c =>
    ⟨c • u, by simp [hu]⟩
  rw [LinearMap.range_prod_eq hsup, hf,
    ((⊤ : Submodule ℂ ℂ).prodEquiv (LinearMap.range A)).finrank_eq,
    finrank_prod, finrank_top, finrank_self]

private theorem ker_eq_inf_sup_span_of_unit (f : U →ₗ[ℂ] ℂ) (A : U →ₗ[ℂ] T)
    (u : U) (hu : f u = 1) (ha : A u = 0) :
    LinearMap.ker A = (LinearMap.ker f ⊓ LinearMap.ker A) ⊔ ℂ ∙ u := by
  have hu_ker : ℂ ∙ u ≤ LinearMap.ker A :=
    (Submodule.span_singleton_le_iff_mem u (LinearMap.ker A)).mpr (LinearMap.mem_ker.mpr ha)
  refine le_antisymm ?_ (sup_le inf_le_right hu_ker)
  intro x hx
  have hAx : A x = 0 := hx
  exact Submodule.mem_sup.mpr ⟨x - f x • u, ⟨by simp [hu], by simp [ha, hAx]⟩,
    f x • u, Submodule.mem_span_singleton.mpr ⟨f x, rfl⟩, sub_add_cancel _ _⟩

end

/-- Two arc substitutions of the same rank have compatible linear changes of
coordinates preserving the augmentation and the constants (Lemma 17.1,
`trrank.tex`, and the substitution in `fxeliminate.tex`). -/
theorem exists_equiv_arc {U V T : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (f : U →ₗ[ℂ] ℂ) (g : V →ₗ[ℂ] ℂ) (u : U) (v : V)
    (hu : f u = 1) (hv : g v = 1)
    (A : U →ₗ[ℂ] T) (B : V →ₗ[ℂ] T) (ha : A u = 0) (hb : B v = 0)
    (hd : finrank ℂ U = finrank ℂ V)
    (hr : finrank ℂ (LinearMap.range A) = finrank ℂ (LinearMap.range B)) :
    ∃ (e : U ≃ₗ[ℂ] V) (w : T ≃ₗ[ℂ] T),
      e u = v ∧ (∀ x, g (e x) = f x) ∧ ∀ x, w (A x) = B (e x) := by
  have hr' : finrank ℂ ↥(LinearMap.ker f ⊓ LinearMap.ker A) =
      finrank ℂ ↥(LinearMap.ker g ⊓ LinearMap.ker B) := by
    have h₁ := (f.prod A).finrank_range_add_finrank_ker
    have h₂ := (g.prod B).finrank_range_add_finrank_ker
    rw [finrank_range_prod_of_unit f A u hu ha, LinearMap.ker_prod] at h₁
    rw [finrank_range_prod_of_unit g B v hv hb, LinearMap.ker_prod] at h₂
    omega
  obtain ⟨e, he, heg, hmap⟩ := exists_equiv_augmented f g u v hu hv
    (LinearMap.ker f ⊓ LinearMap.ker A) (LinearMap.ker g ⊓ LinearMap.ker B)
    inf_le_left inf_le_left hd hr'
  have hker : (LinearMap.ker A).map e.toLinearMap = LinearMap.ker B := by
    rw [ker_eq_inf_sup_span_of_unit f A u hu ha,
      ker_eq_inf_sup_span_of_unit g B v hv hb, Submodule.map_sup, hmap, Submodule.map_span]
    simp [he]
  have hcompKer : LinearMap.ker A = LinearMap.ker (B.comp e.toLinearMap) := by
    rw [LinearMap.ker_comp, ← hker, Submodule.comap_map_eq_of_injective e.injective]
  have hcompRange : LinearMap.range (B.comp e.toLinearMap) = LinearMap.range B :=
    LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr e.surjective)
  let r : LinearMap.range A ≃ₗ[ℂ] LinearMap.range B :=
    A.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hcompKer).trans
      ((B.comp e.toLinearMap).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hcompRange)))
  obtain ⟨w, hw⟩ := Submodule.exists_linearEquiv_restrict_eq r
  refine ⟨e, w, he, heg, fun x => ?_⟩
  have hx : A x ∈ LinearMap.range A := LinearMap.mem_range_self A x
  simpa [r] using (hw ⟨A x, hx⟩).symm

end

end SectionConjecture.LogBound.JointPlan.Centres
