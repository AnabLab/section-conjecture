import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Nilpotence of the mod-`p` augmentation ideal

This is the finite group algebra input to the degree argument for draft §5,
Lemma 5.2. It applies to every finite `p`-group.
-/

namespace SectionConjecture.Standard

universe u

section FiniteGroup

variable {p : ℕ} [Fact p.Prime] {Q : Type u} [Group Q] [Finite Q]

local notation "A" => MonoidAlgebra (ZMod p) Q
local notation "ε" => MonoidAlgebra.lift (ZMod p) (ZMod p) Q 1
local notation "I" => RingHom.ker (AlgHom.toRingHom (MonoidAlgebra.lift (ZMod p) (ZMod p) Q 1))

omit [Fact p.Prime] [Finite Q] in
/-- On a vector fixed by all group elements, an element of the group algebra acts through
its augmentation. -/
private theorem smul_eq_augmentation_of_fixed {M : Type u} [AddCommGroup M] [Module A M]
    (v : M) (hv : ∀ q : Q, MonoidAlgebra.of (ZMod p) Q q • v = v) (a : A) :
    a • v = algebraMap (ZMod p) A (ε a) • v := by
  induction a using MonoidAlgebra.induction_on with
  | of q => simpa only [MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, one_smul] using hv q
  | add a b ha hb => rw [add_smul, ha, hb, map_add, map_add, add_smul]
  | smul r a ha =>
      rw [Algebra.smul_def, mul_smul, ha, map_mul, AlgHom.commutes, map_mul, mul_smul]
      rfl

omit [Finite Q] in
private theorem exists_pow_augmentation_annihilates (hQ : IsPGroup p Q) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Finite M], Nat.card M = d →
      ∃ n : ℕ, ∀ a ∈ I ^ n, ∀ m : M, a • m = 0 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M _ _ _ hd
    by_cases hM : Subsingleton M
    · exact ⟨0, fun _ _ _ ↦ hM.elim _ _⟩
    let : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    have hpM : p ∣ Nat.card M := by
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      have hp0 : (p : A) = 0 := by
        rw [← map_natCast (algebraMap (ZMod p) A), ZMod.natCast_self, map_zero]
      have hpm : p • m = 0 := by
        rw [← Nat.cast_smul_eq_nsmul A, hp0, zero_smul]
      have hmo : addOrderOf m = p := addOrderOf_eq_prime_iff.mpr ⟨hpm, hm⟩
      rw [← hmo]
      exact addOrderOf_dvd_natCard m
    let : MulAction Q M := MulAction.compHom M (MonoidAlgebra.of (ZMod p) Q)
    have hzero : (0 : M) ∈ MulAction.fixedPoints Q M := fun q ↦
      smul_zero (MonoidAlgebra.of (ZMod p) Q q)
    obtain ⟨v, hfix, hv⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hpM hzero
    let L : Submodule A M := Submodule.span A {v}
    let : Finite (M ⧸ L) := Finite.of_surjective _ (Submodule.mkQ_surjective L)
    have hd' : Nat.card (M ⧸ L) < d := by
      rw [← hd]
      let : Fintype M := Fintype.ofFinite M
      let : Fintype (M ⧸ L) := Fintype.ofFinite (M ⧸ L)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_surjective_not_injective L.mkQ (Submodule.mkQ_surjective L)
        (fun hinj ↦ hv.symm (hinj ?_))
      rw [map_zero]
      exact (Submodule.Quotient.mk_eq_zero L).2 (Submodule.mem_span_singleton_self v)
    obtain ⟨n, hn⟩ := ih (Nat.card (M ⧸ L)) hd' (M ⧸ L) rfl
    have hkill (a : A) (ha : a ∈ I) (m : M) (hm : m ∈ L) : a • m = 0 := by
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hm
      rw [smul_smul, smul_eq_augmentation_of_fixed v hfix]
      have hab : ε (a * b) = 0 := Ideal.mul_mem_right b I ha
      rw [hab, map_zero, zero_smul]
    refine ⟨n + 1, fun a ha m ↦ ?_⟩
    rw [Ideal.IsTwoSided.pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      rw [mul_smul]
      apply hkill a ha
      apply (Submodule.Quotient.mk_eq_zero L).mp
      rw [Submodule.Quotient.mk_smul]
      exact hn b hb (Submodule.Quotient.mk m)
    · intro a b ha hb
      rw [add_smul, ha, hb, zero_add]

/-- The augmentation ideal of the group algebra of a finite `p`-group over `ZMod p`
is nilpotent. On every nonzero finite module a fixed vector gives a submodule killed by
the augmentation ideal, so induction on the module cardinality gives nilpotence. -/
theorem augmentationIdeal_nilpotent (hQ : IsPGroup p Q) :
    ∃ n : ℕ, (RingHom.ker (MonoidAlgebra.lift (ZMod p) (ZMod p) Q 1).toRingHom) ^ n = ⊥ := by
  let : Finite A := Finite.of_injective (fun a : A ↦ fun q : Q ↦ a.coeff q)
    (fun _ _ h ↦ MonoidAlgebra.ext (Finsupp.ext (congrFun h)))
  obtain ⟨n, hn⟩ := exists_pow_augmentation_annihilates hQ (Nat.card A) A rfl
  refine ⟨n, le_antisymm ?_ bot_le⟩
  intro a ha
  have haz := hn a ha (1 : A)
  simpa only [Ideal.mem_bot, smul_eq_mul, mul_one] using haz

end FiniteGroup

end SectionConjecture.Standard
