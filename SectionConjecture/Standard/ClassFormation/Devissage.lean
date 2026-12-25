import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.GroupTheory.PGroup
import SectionConjecture.Standard.ClassFormation.Basic

/-! Dévissage for finite primary modules with an action through a p-group. -/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian Limits

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
@[instance_reducible]
private def quotientAction (M : DiscreteMod G) : MulAction (G ⧸ M.obj.ρ.ker) M.obj.V := by
  let f := QuotientGroup.lift M.obj.ρ.ker M.obj.ρ le_rfl
  refine
    { smul := fun g x ↦ f g x
      one_smul := fun x ↦ by
        change f 1 x = x
        rw [map_one]
        rfl
      mul_smul := fun g h x ↦ by
        change f (g * h) x = f g (f h x)
        rw [map_mul]
        rfl }

omit [IsTopologicalGroup G] in
private theorem exists_fixed_order_p (M : DiscreteMod G) [Finite M.obj.V] [Nontrivial M.obj.V]
    (p : ℕ) (hp : p.Prime) (hM : ∃ k : ℕ, ∀ x : M.obj.V, p ^ k • x = 0)
    (hG : IsPGroup p (G ⧸ M.obj.ρ.ker)) :
    ∃ x : M.obj.V, x ≠ 0 ∧ p • x = 0 ∧ ∀ g : G, M.obj.ρ g x = x := by
  classical
  let := quotientAction M
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hM
  have hA : IsPGroup p (Multiplicative M.obj.V) := fun x ↦ ⟨k, hk x.toAdd⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : Multiplicative M.obj.V)
  have hdiv : p ∣ Nat.card M.obj.V := (hA.dvd_orderOf ha).trans (orderOf_dvd_natCard a)
  have hz : (0 : M.obj.V) ∈ MulAction.fixedPoints (G ⧸ M.obj.ρ.ker) M.obj.V := by
    intro g
    change QuotientGroup.lift M.obj.ρ.ker M.obj.ρ le_rfl g 0 = 0
    exact map_zero _
  obtain ⟨x, hx, hx0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M.obj.V hdiv hz
  have hfix (g : G) : M.obj.ρ g x = x := hx (QuotientGroup.mk' _ g)
  have he : ∃ n : ℕ, p ^ n • x = 0 := ⟨k, hk x⟩
  have hn : 0 < Nat.find he := Nat.pos_of_ne_zero fun hn ↦ hx0 (by
    have hh := Nat.find_spec he
    rw [hn, pow_zero, one_smul] at hh
    exact hh.symm)
  refine ⟨p ^ (Nat.find he - 1) • x, Nat.find_min he (Nat.sub_lt hn Nat.one_pos), ?_, fun g ↦ ?_⟩
  · rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn]
    exact Nat.find_spec he
  · rw [map_nsmul, hfix]

omit [IsTopologicalGroup G] in
private theorem exists_cyclic_mono (M : DiscreteMod G) (p : ℕ) (hp : p.Prime)
    (x : M.obj.V) (hx0 : x ≠ 0) (hxp : p • x = 0) (hx : ∀ g : G, M.obj.ρ g x = x) :
    ∃ i : trivialZMod G p ⟶ M, Function.Injective i.hom.hom ∧ i.hom.hom (ULift.up 1) = x := by
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.lift p ⟨zmultiplesHom M.obj.V x, by
    change (p : ℤ) • x = 0
    exact_mod_cast hxp⟩
  have hf (a : ℤ) : f (a : ZMod p) = a • x := ZMod.lift_coe _ _ _
  have hfi : Function.Injective f := by
    apply (ZMod.lift_injective p).mpr
    intro a ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← addOrderOf_eq_prime hxp hx0,
      addOrderOf_dvd_iff_zsmul_eq_zero]
    exact ha
  let f' : ULift.{u} (ZMod p) →+ M.obj.V := f.comp AddEquiv.ulift.toAddMonoidHom
  let : Module ℤ M.obj.V := M.obj.hV2
  let : Module ℤ (trivialZMod G p).obj.V := (trivialZMod G p).obj.hV2
  let l : (trivialZMod G p).obj.V →ₗ[ℤ] M.obj.V :=
    { toFun := f'
      map_add' := map_add f'
      map_smul' := fun a b ↦ by
        change f' ((trivialZMod G p).obj.hV2.smul a b) = M.obj.hV2.smul a (f' b)
        simp only [int_smul_eq_zsmul, map_zsmul] }
  let i : trivialZMod G p ⟶ M := ObjectProperty.homMk (Rep.ofHom ⟨l, fun g ↦ by
    apply LinearMap.ext
    intro a
    change f a.down = M.obj.ρ g (f a.down)
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective a.down
    rw [← hz, hf, map_zsmul, hx]⟩)
  refine ⟨i, hfi.comp AddEquiv.ulift.injective, ?_⟩
  change f 1 = x
  simpa only [Int.cast_one, one_zsmul] using hf 1

omit [IsTopologicalGroup G] in
private lemma pAction_of_surj {M Q : DiscreteMod G} (π : M ⟶ Q)
    (hπ : Function.Surjective π.hom.hom) (p : ℕ)
    (hG : IsPGroup p (G ⧸ M.obj.ρ.ker)) : IsPGroup p (G ⧸ Q.obj.ρ.ker) := by
  have hle : M.obj.ρ.ker ≤ Q.obj.ρ.ker := by
    intro g hg
    change M.obj.ρ g = 1 at hg
    change Q.obj.ρ g = 1
    refine DFunLike.ext _ _ fun q ↦ ?_
    obtain ⟨m, rfl⟩ := hπ q
    rw [← Rep.hom_comm_apply, hg]
    rfl
  have hc : M.obj.ρ.ker ≤ Q.obj.ρ.ker.comap (MonoidHom.id G) := hle
  exact hG.of_surjective (QuotientGroup.map _ _ (MonoidHom.id G) hc)
    (QuotientGroup.map_surjective_of_surjective _ _ (MonoidHom.id G)
      (QuotientGroup.mk'_surjective _) hc)

set_option maxHeartbeats 400000 in
/-- The vanishing for the trivial cyclic module extends to finite primary modules
whose action factors through a p-group. A fixed line of order p gives the submodule
for the induction in Milne, *Arithmetic Duality Theorems*, I.1.8. -/
theorem subsingleton_ext_of_pPrimary_pAction (C M : DiscreteMod G) [Finite M.obj.V]
    (p r : ℕ) (hp : p.Prime) (hM : ∃ k : ℕ, ∀ x : M.obj.V, p ^ k • x = 0)
    (hG : IsPGroup p (G ⧸ M.obj.ρ.ker)) (hC : Subsingleton (Ext (trivialZMod G p) C r)) :
    Subsingleton (Ext M C r) := by
  suffices hh : ∀ n : ℕ, ∀ (A : DiscreteMod G) [Finite A.obj.V],
      Nat.card A.obj.V = n → (∃ k : ℕ, ∀ x : A.obj.V, p ^ k • x = 0) →
      IsPGroup p (G ⧸ A.obj.ρ.ker) → Subsingleton (Ext A C r) from
    hh _ M rfl hM hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ hcard hA hG
    by_cases htriv : Subsingleton A.obj.V
    · refine subsingleton_of_forall_eq (0 : Ext A C r) fun x ↦ ?_
      have hid : (𝟙 A : A ⟶ A) = 0 := by
        apply ObjectProperty.hom_ext
        apply Rep.hom_ext
        exact DFunLike.ext _ _ fun _ ↦ htriv.elim _ _
      have hx := Ext.mk₀_id_comp x
      rw [hid, Ext.mk₀_zero, Ext.zero_comp] at hx
      exact hx.symm
    have : Nontrivial A.obj.V := not_subsingleton_iff_nontrivial.mp htriv
    obtain ⟨x, hx0, hxp, hx⟩ := exists_fixed_order_p A p hp hA hG
    obtain ⟨i, hi, hix⟩ := exists_cyclic_mono A p hp x hx0 hxp hx
    have : Mono i := (smooth G).ι.mono_of_mono_map ((Rep.mono_iff_injective _).mpr hi)
    let Q := cokernel i
    let π : A ⟶ Q := cokernel.π i
    let S := ShortComplex.mk i π (cokernel.condition i)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
    have hπ : Function.Surjective π.hom.hom :=
      (Rep.epi_iff_surjective ((smooth G).ι.map π)).mp (by infer_instance)
    let : Finite Q.obj.V := Finite.of_surjective _ hπ
    have hlt : Nat.card Q.obj.V < n := by
      classical
      have := Fintype.ofFinite A.obj.V
      have := Fintype.ofFinite Q.obj.V
      rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_surjective_not_injective _ hπ
      intro hinj
      apply hx0
      apply hinj
      have h := congrArg (fun f : trivialZMod G p ⟶ Q ↦ f.hom.hom (ULift.up 1))
        (cokernel.condition i)
      change π.hom.hom (i.hom.hom (ULift.up 1)) = 0 at h
      rw [hix] at h
      exact h.trans (map_zero π.hom.hom).symm
    have hQ : ∃ k : ℕ, ∀ x : Q.obj.V, p ^ k • x = 0 := by
      obtain ⟨k, hk⟩ := hA
      refine ⟨k, fun y ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hπ y
      rw [← map_nsmul, hk, map_zero]
    have hQC := ih _ hlt Q rfl hQ (pAction_of_surj π hπ p hG)
    refine subsingleton_of_forall_eq (0 : Ext A C r) fun z ↦ ?_
    have hz : (Ext.mk₀ S.f).comp z (zero_add r) = 0 := hC.elim _ _
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₂ hS C z hz
    have hw0 : w = (0 : Ext S.X₃ C r) := hQC.elim _ _
    rw [hw0, Ext.comp_zero] at hw
    exact hw.symm

end SectionConjecture.Standard.DiscreteMod
