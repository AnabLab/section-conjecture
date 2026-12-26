import SectionConjecture.Standard.ClassFormation.Basic

/-!
# `α¹` for `ℤ/n` does not depend on the invariant maps

Let `ι, ι' : H²(G, C) → ℚ/ℤ` be injective maps, each of which maps onto the `n`-torsion of `ℚ/ℤ`.
On the `n`-torsion of `H²(G, C)` they differ by an integer `k` that is a unit modulo `n`. The
values of `α¹(G, ℤ/n) : Ext¹_G(ℤ/n, C) → Hom(H¹(G, ℤ/n), ℚ/ℤ)` lie in this torsion, so
`α¹` for `ι'` is `k` times `α¹` for `ι`, and one is bijective if and only if the other is. For a
`p`-class formation the invariant maps have these properties for `n = p^m` (J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., Chapter I, §1: the invariant maps are determined up to
such a unit by the axioms).

Main result: `IsPClassFormation.bijective_alphaMap_one_iff`.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
private lemma nsmul_id_trivialZMod (n : ℕ) : n • 𝟙 (trivialZMod G n) = 0 := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun x ↦ ?_
  apply ULift.ext
  change n • x.down = 0
  simp

/-- `Ext_G^r(X, ℤ/n)` is killed by `n`. -/
theorem nsmul_ext_trivialZMod_eq_zero {X : DiscreteMod G} {r : ℕ} (n : ℕ)
    (y : Ext X (trivialZMod G n) r) : n • y = 0 := by
  have h : y.comp (Ext.mk₀ (n • 𝟙 (trivialZMod G n))) (add_zero r) = n • y := by
    rw [show Ext.mk₀ (n • 𝟙 (trivialZMod G n)) = n • Ext.mk₀ (𝟙 _) from
      map_nsmul Ext.addEquiv₀.symm n _]
    change (y.precomp (trivialZMod G n) (add_zero r)) (n • Ext.mk₀ (𝟙 _)) = _
    rw [map_nsmul]
    change n • y.comp (Ext.mk₀ (𝟙 _)) (add_zero r) = _
    rw [Ext.comp_mk₀_id]
  rw [← h, nsmul_id_trivialZMod, Ext.mk₀_zero, Ext.comp_zero]

end SectionConjecture.Standard.DiscreteMod

namespace AddCircle

/-- An element of `ℚ/ℤ` killed by `n > 0` is an integer multiple of `1/n`. -/
theorem exists_zsmul_eq_of_nsmul_eq_zero {n : ℕ} (hn : 0 < n) (u : AddCircle (1 : ℚ))
    (hu : n • u = 0) : ∃ j : ℤ, j • ((1 / n : ℚ) : AddCircle (1 : ℚ)) = u := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hu' : ((n • q : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [AddCircle.coe_nsmul]
    exact hu
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hu'
  refine ⟨j, ?_⟩
  rw [← AddCircle.coe_zsmul]
  congr 1
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [zsmul_eq_mul, mul_one] at hj
  rw [nsmul_eq_mul] at hj
  rw [zsmul_eq_mul, hj]
  field_simp

/-- If `f : A → ℚ/ℤ` is injective and maps onto the `n`-torsion of `ℚ/ℤ`, then every additive
map `g : A → ℚ/ℤ` is an integer multiple of `f` on the `n`-torsion of `A`. -/
theorem exists_zsmul_eq_of_injective {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (f g : A →+ AddCircle (1 : ℚ)) (hf : Function.Injective f)
    (honto : ∀ a : AddCircle (1 : ℚ), n • a = 0 → ∃ x, f x = a) :
    ∃ k : ℤ, ∀ z : A, n • z = 0 → g z = k • f z := by
  set e : AddCircle (1 : ℚ) := ((1 / n : ℚ) : AddCircle (1 : ℚ))
  have he : n • e = 0 := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel hn', AddCircle.coe_period]
  obtain ⟨a, ha⟩ := honto e he
  have hna : n • a = 0 := hf (by rw [map_nsmul, ha, he, map_zero])
  obtain ⟨k, hk⟩ := exists_zsmul_eq_of_nsmul_eq_zero hn (g a) (by rw [← map_nsmul, hna, map_zero])
  refine ⟨k, fun z hz ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_zsmul_eq_of_nsmul_eq_zero hn (f z) (by rw [← map_nsmul, hz, map_zero])
  have hz' : z = j • a := hf (by rw [map_zsmul, ha, hj])
  rw [hz', map_zsmul, map_zsmul, ← hk, ha, smul_smul, smul_smul, mul_comm]

end AddCircle

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`α¹(G, ℤ/n)` and the choice of invariant map.** Let `ι, ι' : H²(G, C) → ℚ/ℤ` be injective,
each mapping onto the `n`-torsion of `ℚ/ℤ`. If `α¹(G, ℤ/n)` is bijective for `ι`, it is bijective
for `ι'`: on the `n`-torsion of `H²(G, C)`, where the products `y ∘ x` lie, `ι' = k • ι` and
`ι = k' • ι'` for integers `k, k'`. -/
theorem bijective_alphaMap_one_trivialZMod_of_bijective {C : DiscreteMod G} {n : ℕ} (hn : 0 < n)
    {ι ι' : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ)} (hι : Function.Injective ι)
    (hι' : Function.Injective ι') (honto : ∀ a : AddCircle (1 : ℚ), n • a = 0 → ∃ x, ι x = a)
    (honto' : ∀ a : AddCircle (1 : ℚ), n • a = 0 → ∃ x, ι' x = a)
    (h : Function.Bijective (alphaMap ι (trivialZMod G n) 1 (by norm_num))) :
    Function.Bijective (alphaMap ι' (trivialZMod G n) 1 (by norm_num)) := by
  obtain ⟨k, hk⟩ := AddCircle.exists_zsmul_eq_of_injective hn ι ι' hι honto
  obtain ⟨k', hk'⟩ := AddCircle.exists_zsmul_eq_of_injective hn ι' ι hι' honto'
  have htor : ∀ (x : Ext (trivialZMod G n) C 1) (y : Ext (trivialZ G) (trivialZMod G n) (2 - 1)),
      n • y.comp x (Nat.sub_add_cancel (by norm_num)) = 0 := fun x y ↦ by
    change n • (x.postcomp (trivialZ G) (Nat.sub_add_cancel (by norm_num))) y = 0
    rw [← map_nsmul, nsmul_ext_trivialZMod_eq_zero, map_zero]
  have hα : ∀ x, alphaMap ι' (trivialZMod G n) 1 (by norm_num) x =
      k • alphaMap ι (trivialZMod G n) 1 (by norm_num) x := fun x ↦
    AddMonoidHom.ext fun y ↦ hk _ (htor x y)
  have hα' : ∀ x, alphaMap ι (trivialZMod G n) 1 (by norm_num) x =
      k' • alphaMap ι' (trivialZMod G n) 1 (by norm_num) x := fun x ↦
    AddMonoidHom.ext fun y ↦ hk' _ (htor x y)
  refine ⟨fun x₁ x₂ hx ↦ h.1 ?_, fun φ ↦ ?_⟩
  · rw [hα' x₁, hα' x₂, hx]
  · obtain ⟨x, hx⟩ := h.2 (k' • φ)
    refine ⟨x, AddMonoidHom.ext fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := honto' (φ y) (by
      rw [← map_nsmul, nsmul_ext_trivialZMod_eq_zero, map_zero])
    have hnz : n • z = 0 := hι' (by
      rw [map_nsmul, hz, map_zero, ← map_nsmul, nsmul_ext_trivialZMod_eq_zero, map_zero])
    rw [hα, hx, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, ← hz, ← hk' z hnz,
      ← hk z hnz]

/-- **`α¹(U, ℤ/p^m)` does not depend on the invariant maps of a `p`-class formation.** For two
families of invariant maps making `(G, C)` a `p`-class formation, every open subgroup `U` and
every `m`, `α¹(U, ℤ/p^m)` is bijective for one family if and only if it is for the other. -/
theorem IsPClassFormation.bijective_alphaMap_one_iff {p : ℕ} (hp : p.Prime) {C : DiscreteMod G}
    {inv inv' : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)}
    (h : IsPClassFormation p C inv) (h' : IsPClassFormation p C inv') (U : Subgroup G)
    (hU : IsOpen (U : Set G)) (m : ℕ) :
    Function.Bijective (alphaMap (inv U) (trivialZMod U (p ^ m)) 1 (by norm_num)) ↔
      Function.Bijective (alphaMap (inv' U) (trivialZMod U (p ^ m)) 1 (by norm_num)) := by
  have hpm : 0 < p ^ m := pow_pos hp.pos m
  have honto := fun a (ha : p ^ m • a = 0) ↦ h.inv_surjective_pPrimary U hU a ⟨m, ha⟩
  have honto' := fun a (ha : p ^ m • a = 0) ↦ h'.inv_surjective_pPrimary U hU a ⟨m, ha⟩
  exact ⟨bijective_alphaMap_one_trivialZMod_of_bijective hpm (h.inv_injective U hU)
      (h'.inv_injective U hU) honto honto',
    bijective_alphaMap_one_trivialZMod_of_bijective hpm (h'.inv_injective U hU)
      (h.inv_injective U hU) honto' honto⟩

end SectionConjecture.Standard.DiscreteMod
