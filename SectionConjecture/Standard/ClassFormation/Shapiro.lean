import Mathlib.Data.Nat.Factorization.Basic
import SectionConjecture.Standard.ClassFormation.Coinduction
import SectionConjecture.Standard.ClassFormation.Induced
import SectionConjecture.Standard.ClassFormation.Transfer

/-!
# Restriction of class formation invariants

The top subgroup identifies a group's cohomology with the subgroup-indexed
version used in the class formation axioms.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G H J : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

/-- Restriction on cohomology applies the exact restriction functor to the Ext class.
The trivial module is definitionally preserved. -/
theorem resExt_apply (φ : H →ₜ* G) (A : DiscreteMod G) (n : ℕ)
    (x : Ext (trivialZ G) A n) :
    resExt φ A n x = x.mapExactFunctor (res φ) := by
  change (Ext.mk₀ (𝟙 (trivialZ H))).comp (x.mapExactFunctor (res φ)) (zero_add n) = _
  exact Ext.mk₀_id_comp _

/-- Two successive restrictions on cohomology compose as their group homomorphisms do. -/
theorem resExt_comp_apply (φ : H →ₜ* G) (ψ : J →ₜ* H) (A : DiscreteMod G) (n : ℕ)
    (x : Ext (trivialZ G) A n) :
    resExt ψ ((res φ).obj A) n (resExt φ A n x) = resExt (φ.comp ψ) A n x := by
  have hφ := congrArg (fun e : Ext (trivialZ H) ((res φ).obj A) n =>
    e.mapExactFunctor (res ψ)) (resExt_apply φ A n x)
  exact (resExt_apply ψ ((res φ).obj A) n (resExt φ A n x)).trans
    (hφ.trans ((Ext.comp_mapExactFunctor x (res φ) (res ψ)).symm.trans
      (resExt_apply (φ.comp ψ) A n x).symm))

/-- The top subgroup has the same cohomology as the ambient group. -/
theorem bijective_resExt_top (C : DiscreteMod G) (r : ℕ) :
    Function.Bijective (resExt (subgroupIncl (⊤ : Subgroup G)) C r) := by
  let i := subgroupIncl (⊤ : Subgroup G)
  let j : G →ₜ* (⊤ : Subgroup G) :=
    ⟨Subgroup.topEquiv.symm.toMonoidHom, by
      apply continuous_induced_rng.2
      change Continuous (id : G → G)
      exact continuous_id⟩
  let f := resExt i C r
  let g := resExt j ((res i).obj C) r
  have left (x : Ext (trivialZ G) C r) : g (f x) = x :=
    (resExt_comp_apply i j C r x).trans
      ((resExt_apply (i.comp j) C r x).trans (Ext.id_mapExactFunctor x))
  have right (x : Ext (trivialZ (⊤ : Subgroup G)) ((res i).obj C) r) : f (g x) = x :=
    (resExt_comp_apply j i ((res i).obj C) r x).trans
      ((resExt_apply (j.comp i) ((res i).obj C) r x).trans (Ext.id_mapExactFunctor x))
  exact ⟨(show Function.LeftInverse g f from left).injective,
    (show Function.RightInverse g f from right).surjective⟩

/-- The invariant of a restricted class is multiplied by the subgroup index
(Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, (1.1b)). -/
theorem IsPClassFormation.inv_resExt {p : ℕ} {C : DiscreteMod G}
    {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}
    (h : IsPClassFormation p C inv) (U : Subgroup G) (hU : IsOpen (U : Set G))
    (x : Ext (trivialZ G) C 2) :
    inv U (resExt (subgroupIncl U) C 2 x) = U.index • invTop inv x := by
  have hcomp : resSub (show U ≤ ⊤ from le_top) C 2
      (resExt (subgroupIncl (⊤ : Subgroup G)) C 2 x) = resExt (subgroupIncl U) C 2 x :=
    resExt_comp_apply (subgroupIncl (⊤ : Subgroup G)) (subgroupInclusion le_top) C 2 x
  rw [← hcomp, h.inv_resSub ⊤ U hU le_top, Subgroup.relIndex_top_right]
  rfl

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem bezout_nsmul {A : Type*} [AddCommGroup A] {a b : ℕ} (h : a.Coprime b) :
    ∃ i j : ℤ, ∀ x : A, i • (a • x) + j • (b • x) = x := by
  obtain ⟨i, j, hij⟩ := h.isCoprime
  refine ⟨i, j, fun x ↦ ?_⟩
  simpa only [add_smul, mul_smul, natCast_zsmul, one_smul] using
    congrArg (fun z : ℤ ↦ z • x) hij

variable {p : ℕ} {C : DiscreteMod G}
  {inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}

private theorem divide_primary (hp : p.Prime) {d : ℕ} (hd : d ≠ 0)
    (a : AddCircle (1 : ℚ)) (k : ℕ) (hk : p ^ k • a = 0) :
    ∃ b : AddCircle (1 : ℚ), d • b = a ∧ ∃ l : ℕ, p ^ l • b = 0 := by
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul (AddCircle (1 : ℚ)) ℤ
    (show (↑(p ^ e : ℕ) : ℤ) ≠ 0 by exact_mod_cast pow_ne_zero e hp.ne_zero) a
  change (↑(p ^ e : ℕ) : ℤ) • y = a at hy
  rw [natCast_zsmul] at hy
  have hy' : p ^ (k + e) • y = 0 := by rw [pow_add, mul_smul, hy, hk]
  obtain ⟨i, j, hij⟩ := bezout_nsmul (A := AddCircle (1 : ℚ))
    (hp.coprime_pow_of_not_dvd (m := k + e) hm)
  have he := hij y
  rw [hy', smul_zero, add_zero] at he
  refine ⟨i • y, ?_, k + e, ?_⟩
  · rw [mul_smul, smul_comm m i, he, hy]
  · rw [smul_comm, hy', smul_zero]

/-- Every invariant is divisible by the class formation prime, including invariants
whose orders have other prime factors. -/
theorem IsPClassFormation.surjective_nsmul (h : IsPClassFormation p C inv)
    (hp : p.Prime) (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Function.Surjective (fun x : cohSub U C 2 ↦ p • x) := by
  intro x
  have hx : IsOfFinAddOrder (inv U x) := by
    have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
    refine QuotientAddGroup.induction_on (inv U x) fun q ↦ ?_
    exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q, by simp⟩
  obtain ⟨n, hn, hn'⟩ := hx.exists_nsmul_eq_zero
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  rw [mul_smul] at hn'
  obtain ⟨b, hb, hb'⟩ := divide_primary hp hp.ne_zero _ e hn'
  obtain ⟨y, hy⟩ := h.inv_surjective_pPrimary U hU _ hb'
  have hy' : p • y = m • x := h.inv_injective U hU (by rw [map_nsmul, hy, hb, map_nsmul])
  obtain ⟨i, j, hij⟩ := bezout_nsmul (A := cohSub U C 2) (hp.coprime_iff_not_dvd.mpr hm)
  refine ⟨i • x + j • y, ?_⟩
  change p • (i • x + j • y) = x
  rw [smul_add, smul_comm p i, smul_comm p j, hy', hij]

omit [IsTopologicalGroup G] in
variable (G) in
private theorem cyclic_id_zero (n : ℕ) : n • 𝟙 (trivialZMod G n) = 0 := by
  apply ObjectProperty.hom_ext
  ext x
  change n • x.down = (0 : ZMod n)
  simp [nsmul_eq_mul]

private theorem cyclic_pair_zero {n r s : ℕ} (y : Ext (trivialZ G) (trivialZMod G n) s)
    (x : Ext (trivialZMod G n) C r) (h : s + r = 2) :
    n • y.comp x h = 0 := by
  let f : (trivialZMod G n ⟶ trivialZMod G n) →+ Ext (trivialZMod G n) C r :=
    (x.postcomp _ (zero_add r)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have hx : n • x = 0 := by
    have hfx : f (𝟙 _) = x := Ext.mk₀_id_comp _
    rw [← hfx, ← map_nsmul, cyclic_id_zero G n, map_zero]
  change n • (y.precomp C h) x = 0
  rw [← map_nsmul, hx, map_zero]

private theorem bijective_pairing {A B D E : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]
    (e : A ≃+ B) (d : D ≃+ E) (P : A →+ (D →+ AddCircle (1 : ℚ)))
    (Q : B →+ (E →+ AddCircle (1 : ℚ))) (h : ∀ x y, P x y = Q (e x) (d y))
    (hQ : Function.Bijective Q) : Function.Bijective P := by
  constructor
  · intro x x' hxx
    apply e.injective
    apply hQ.1
    ext z
    obtain ⟨y, rfl⟩ := d.surjective z
    rw [← h, ← h, hxx]
  · intro χ
    obtain ⟨b, hb⟩ := hQ.2 (χ.comp d.symm.toAddMonoidHom)
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, AddMonoidHom.ext fun y ↦ ?_⟩
    rw [h, hb]
    exact congrArg χ (d.symm_apply_apply _)

variable [CompactSpace G]

private theorem restrict_primary (h : IsPClassFormation p C inv) (hp : p.Prime)
    (U : OpenNormalSubgroup G) (x : cohSub U.toSubgroup C 2)
    (k : ℕ) (hk : p ^ k • x = 0) : ∃ z, resExt (subgroupIncl U.toSubgroup) C 2 z = x := by
  have hU := U.toOpenSubgroup.isOpen
  have hd : U.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨a, ha, ha'⟩ := divide_primary hp hd (inv _ x) k (by rw [← map_nsmul, hk, map_zero])
  obtain ⟨w, hw⟩ := h.inv_surjective_pPrimary ⊤ (by simp) _ ha'
  obtain ⟨z, rfl⟩ := (bijective_resExt_top C 2).2 w
  refine ⟨z, h.inv_injective _ hU ?_⟩
  rw [h.inv_resExt _ hU, show invTop inv z = a from hw, ha]

open Limits in
/-- For an induced trivial cyclic module, the two Shapiro isomorphisms transport
Milne's pairing over the subgroup to the one over the whole group. -/
theorem bijective_alphaMap_shapiro (h : IsPClassFormation p C inv) (hp : p.Prime)
    (U : OpenNormalSubgroup G) (F : DiscreteMod U.toSubgroup ⥤ DiscreteMod G)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (l : F ⊣ res (subgroupIncl U.toSubgroup)) (j : res (subgroupIncl U.toSubgroup) ⊣ F)
    (ht : j.unit.app (trivialZ G) ≫ l.counit.app (trivialZ G) = U.toSubgroup.index • 𝟙 _)
    (k r : ℕ) (hr : r ≤ 2)
    (hb : Function.Bijective (alphaMap (inv U.toSubgroup) (trivialZMod U.toSubgroup (p ^ k))
      r hr)) :
    Function.Bijective (alphaMap (invTop inv)
      (F.obj (trivialZMod U.toSubgroup (p ^ k))) r hr) := by
  let M := trivialZMod U.toSubgroup (p ^ k)
  apply bijective_pairing (l.extEquiv (X := M) (Y := C) (n := r))
    (j.extEquiv (X := trivialZ G) (Y := M) (n := 2 - r)).symm _ _ _ hb
  intro x y
  let a := (j.extEquiv.symm y).comp (l.extEquiv x) (Nat.sub_add_cancel hr)
  change invTop inv (y.comp x (Nat.sub_add_cancel hr)) = inv U.toSubgroup a
  rw [← extTransfer_shapiro_comp l j y x]
  obtain ⟨z, hz⟩ := restrict_primary h hp U a k
    (cyclic_pair_zero (j.extEquiv.symm y) (l.extEquiv x) _)
  change invTop inv (extTransfer l j (Z := trivialZ G) (C := C) a) = inv U.toSubgroup a
  rw [← hz, h.inv_resExt _ U.toOpenSubgroup.isOpen, resExt_apply,
    extTransfer_mapExactFunctor_of_trace l j _ ht, map_nsmul]

/-- The pairing for a module coinduced from a trivial finite module can be tested on
the primary cyclic factors over the subgroup (Milne, ADT I, diagram (1.9.1)). -/
theorem induced_alphaMap (U : OpenNormalSubgroup G) (A : Type u)
    [AddCommGroup A] [Finite A] (r : ℕ) (hr : r ≤ 2)
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → IsPClassFormation p C inv)
    (hα : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → ∀ k : ℕ,
      Function.Bijective (alphaMap (inv U.toSubgroup) (trivialZMod U.toSubgroup (p ^ k))
        r hr)) :
    Function.Bijective (alphaMap (invTop inv) (finiteCoind U A) r hr) :=
  bijective_alphaMap_induced (coind U.toOpenSubgroup) A (invTop inv) r hr fun p hp hd k ↦
    bijective_alphaMap_shapiro (hC p hp hd) hp U _
      (coindResAdjunction U.toOpenSubgroup)
      (resCoindAdjunction U.toOpenSubgroup) (coind_unit_counit U.toOpenSubgroup _) k r hr (hα p hp hd k)

end SectionConjecture.Standard.DiscreteMod
