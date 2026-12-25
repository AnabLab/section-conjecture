import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Sylow
import SectionConjecture.Standard.ClassFormation.Coinduction
import SectionConjecture.Standard.ClassFormation.Transfer

/-!
# Detection of Ext vanishing on primary modules

Isolate a primary submodule by the kernel of an integer multiple, then restrict to the
preimage of a Sylow subgroup of the finite action group. The trace identity makes
restriction injective on the relevant primary classes.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory CategoryTheory.Limits Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Restriction to an open subgroup of index prime to `p` detects vanishing of a
`p`-primary Ext class. The proof uses the restriction–transfer identity, as in
Milne, *Arithmetic Duality Theorems*, I.1.8. -/
theorem eq_zero_of_restriction_eq_zero_of_primary (H : OpenSubgroup G) {p : ℕ} (hp : p.Prime)
    (hH : ¬ p ∣ H.toSubgroup.index) {M C : DiscreteMod G} {r : ℕ}
    (e : Ext M C r) (k : ℕ) (hk : p ^ k • e = 0)
    (he : e.mapExactFunctor (res (subgroupIncl H.toSubgroup)) = 0) : e = 0 := by
  have hd : H.toSubgroup.index • e = 0 := by
    rw [← extTransfer_mapExactFunctor_of_trace (coindResAdjunction H) (resCoindAdjunction H)
      H.toSubgroup.index (coind_unit_counit H M) e, he, map_zero]
  obtain ⟨i, j, hij⟩ := (hp.coprime_pow_of_not_dvd (m := k) hH).isCoprime
  simpa only [add_smul, mul_smul, natCast_zsmul, one_smul, hd, hk, smul_zero, add_zero] using
    (congrArg (fun z : ℤ ↦ z • e) hij).symm

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem isPGroup_quotientKer_of_range {J E : Type u} [Group J] [Group E] {p : ℕ}
    (f : J →* E) (h : IsPGroup p f.range) : IsPGroup p (J ⧸ f.ker) :=
  h.of_equiv (QuotientGroup.quotientKerEquivRange f).symm

set_option maxHeartbeats 400000 in
/-- In the Sylow reduction of Milne, *Arithmetic Duality Theorems*, I.1.8, a finite
discrete module restricts to a module with `p`-group action over an open subgroup
of index prime to `p`. This subgroup is the inverse image of a Sylow subgroup
of the finite image of the action. -/
theorem exists_openSubgroup_isPGroup_quotient_ker (M : DiscreteMod G) [Finite M.obj.V]
    {p : ℕ} (hp : p.Prime) :
    ∃ H : OpenSubgroup G, (¬ p ∣ H.toSubgroup.index) ∧
      IsPGroup p (H.toSubgroup ⧸ ((res (subgroupIncl H.toSubgroup)).obj M).obj.ρ.ker) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Module ℤ M.obj.V := M.obj.hV2
  let ρ := M.obj.ρ.asGroupHom
  let Γ := ρ.range
  let q := ρ.rangeRestrict
  let : Finite Γ := Finite.of_injective
    (fun a : Γ ↦ fun x : M.obj.V ↦ a.val.val x) fun _ _ h ↦
      Subtype.ext (Units.ext (DFunLike.ext' h))
  let P : Sylow p Γ := Classical.choice inferInstance
  have hker : q.ker = M.obj.ρ.ker := by
    change ρ.rangeRestrict.ker = M.obj.ρ.ker
    rw [MonoidHom.ker_rangeRestrict]
    exact MonoidHom.ker_toHomUnits M.obj.ρ
  have hker_open : IsOpen (q.ker : Set G) := by
    rw [hker, show (M.obj.ρ.ker : Set G) = ⋂ m : M.obj.V, (stab M.obj m : Set G) by
      ext g
      simp only [SetLike.mem_coe, Set.mem_iInter, MonoidHom.mem_ker, mem_stab]
      exact ⟨fun h m ↦ DFunLike.congr_fun h m, fun h ↦ DFunLike.ext _ _ h⟩]
    exact isOpen_iInter_of_finite M.property
  let K := P.toSubgroup.comap q
  have hK : IsOpen (K : Set G) := by
    refine Subgroup.isOpen_mono (H₁ := q.ker) (fun g hg ↦ ?_) hker_open
    change q g ∈ P.toSubgroup
    rw [MonoidHom.mem_ker.mp hg]
    exact P.toSubgroup.one_mem
  let H : OpenSubgroup G := ⟨K, hK⟩
  refine ⟨H, ?_, ?_⟩
  · change ¬ p ∣ (P.toSubgroup.comap q).index
    rw [Subgroup.index_comap_of_surjective P.toSubgroup ρ.rangeRestrict_surjective]
    exact P.not_dvd_index
  · let A := (res (subgroupIncl H.toSubgroup)).obj M
    let : Module ℤ A.obj.V := A.obj.hV2
    let s := A.obj.ρ.asGroupHom
    have hrange : s.range ≤ P.toSubgroup.map Γ.subtype := by
      rintro x ⟨a, rfl⟩
      exact ⟨q a, a.prop, rfl⟩
    have hP : IsPGroup p s.range := (P.isPGroup'.map Γ.subtype).to_le hrange
    have he := isPGroup_quotientKer_of_range s hP
    have hks : s.ker = A.obj.ρ.ker := MonoidHom.ker_toHomUnits A.obj.ρ
    exact he.of_equiv (QuotientGroup.quotientMulEquivOfEq hks)

/-- A natural number annihilating the coefficient module also annihilates Ext in its first
argument, by precomposition with the same multiple of the identity. -/
theorem nsmul_ext_of_smul_eq_zero (M C : DiscreteMod G) (r n : ℕ)
    (hM : ∀ a : M.obj.V, n • a = 0) (e : Ext M C r) : n • e = 0 := by
  have hm : (n • 𝟙 M : M ⟶ M) = 0 := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine DFunLike.ext _ _ fun a ↦ ?_
    change (((smooth G).ι.map (n • 𝟙 M)).hom a) = (((smooth G).ι.map (0 : M ⟶ M)).hom a)
    rw [Functor.map_nsmul]
    change n • a = 0
    exact hM a
  have he : n • Ext.mk₀ (𝟙 M) = 0 := by
    change n • Ext.addEquiv₀.symm (𝟙 M) = 0
    rw [← map_nsmul, hm, map_zero]
  have hi := congrArg (e.postcomp M (zero_add r)) he
  rw [map_nsmul, map_zero] at hi
  change n • (Ext.mk₀ (𝟙 M)).comp e (zero_add r) = 0 at hi
  rwa [Ext.mk₀_id_comp] at hi

end SectionConjecture.Standard.DiscreteMod

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Limits

omit [IsTopologicalGroup G] in
private theorem card_smul_id (M : DiscreteMod G) [Finite M.obj.V] :
    Nat.card M.obj.V • 𝟙 M = 0 := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun a ↦ ?_
  change ((smooth G).ι.map (Nat.card M.obj.V • 𝟙 M)).hom a =
    ((smooth G).ι.map (0 : M ⟶ M)).hom a
  rw [Functor.map_nsmul]
  change Nat.card M.obj.V • a = 0
  exact card_nsmul_eq_zero'

private theorem nsmul_ext_of_factor {M B C : DiscreteMod G} {r : ℕ}
    (h : Subsingleton (Ext B C r)) (f : M ⟶ B) (g : B ⟶ M) (d : ℕ)
    (hd : f ≫ g = d • 𝟙 M) (x : Ext M C r) : d • x = 0 := by
  let ev : (M ⟶ M) →+ Ext M C r :=
    (x.postcomp _ (zero_add r)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have he : ev (𝟙 _) = x := Ext.mk₀_id_comp _
  rw [← he, ← map_nsmul, ← hd]
  change (Ext.mk₀ (f ≫ g)).comp x (zero_add r) = 0
  rw [← Ext.mk₀_comp_mk₀_assoc, h.elim ((Ext.mk₀ g).comp x (zero_add _)) 0, Ext.comp_zero]

/-- To make Ext vanish for a finite discrete module it suffices to do so on primary
modules for primes dividing its order. Multiplication by the prime-to-`p` part of
the order factors through the kernel of multiplication by the `p`-part. -/
theorem subsingleton_ext_of_primary (M C : DiscreteMod G) [Finite M.obj.V] (r : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card M.obj.V → ∀ B : DiscreteMod G, Finite B.obj.V →
      (∃ k : ℕ, ∀ b : B.obj.V, p ^ k • b = 0) → Subsingleton (Ext B C r)) :
    Subsingleton (Ext M C r) := by
  refine subsingleton_of_forall_eq (0 : Ext M C r) fun x ↦ ?_
  let n := Nat.card M.obj.V
  have hn : n • x = 0 := nsmul_ext_of_smul_eq_zero M C r n (fun _ ↦ card_nsmul_eq_zero') x
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hd
  have hpn := hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  obtain ⟨k, d, hpd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n ≠ 0 from Nat.card_pos.ne') p hp.ne_one
  let π := p ^ k • 𝟙 M
  let B := kernel π
  have hi : Function.Injective (kernel.ι π).hom.hom := by
    apply (Rep.mono_iff_injective ((smooth G).ι.map (kernel.ι π))).mp
    infer_instance
  have hB : Finite B.obj.V := Finite.of_injective _ hi
  have hk (b : B.obj.V) : p ^ k • b = 0 := by
    apply hi
    rw [map_nsmul, map_zero]
    have hc := congrArg (fun f : B ⟶ M ↦ ((smooth G).ι.map f).hom b) (kernel.condition π)
    dsimp only [π] at hc
    rw [Functor.map_comp, Functor.map_nsmul] at hc
    exact hc
  have hz : (d • 𝟙 M) ≫ π = 0 := by
    dsimp only [π]
    rw [Preadditive.nsmul_comp, Category.id_comp, ← mul_smul, mul_comm, ← he]
    exact card_smul_id M
  have hd' := nsmul_ext_of_factor (h p hp hpn B hB ⟨k, hk⟩)
    (kernel.lift π _ hz) (kernel.ι π) d (kernel.lift_ι _ _ _) x
  exact hpd (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd'))

end SectionConjecture.Standard.DiscreteMod
