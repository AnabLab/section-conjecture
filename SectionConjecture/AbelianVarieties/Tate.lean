import OAI.NumberTheory.ShaAV.Pow.Points
import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# The Tate module of an abelian variety in characteristic zero

Combine multiplication and torsion in SAV with TauCeti's inverse limit.
The rank used in Proposition 11.1 (`prop:kummer2`) can simply be
the dimension of the first torsion group over the prime field.
-/

open SAV TauCeti

namespace SectionConjecture.AV

noncomputable section

variable {M : Type} [AddCommGroup M]

theorem card_level_succ {p : ℕ} (hd : Function.Surjective (fun x : M => p • x))
    (n : ℕ) :
    Nat.card (TateModuleLevel p M (n+1)) =
      Nat.card (TateModuleLevel p M n) * Nat.card (TateModuleLevel p M 1) := by
  let f := tateModuleTransition p M n
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := hd x.val
    have hy' : p • y = x.val := hy
    refine ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩, Subtype.ext hy'⟩
    rw [pow_succ, mul_smul, hy']
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.property
  let e : f.ker ≃ TateModuleLevel p M 1 := {
    toFun x := ⟨x.val.val, by
      rw [AddSubgroup.torsionBy.nsmul_iff, pow_one]
      exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
    invFun y := by
      have hy : p • (y : M) = 0 := by
        simpa using AddSubgroup.torsionBy.nsmul_iff.mp y.property
      refine ⟨⟨y.val, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩,
        AddMonoidHom.mem_ker.mpr (Subtype.ext hy)⟩
      rw [pow_succ, mul_smul, hy, smul_zero]
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv,
    Nat.card_congr e]

theorem card_levels {p : ℕ} [Fact p.Prime] (hd : Function.Surjective (fun x : M => p • x))
    (hf : Finite (TateModuleLevel p M 1)) :
    ∃ r : ℕ, ∀ n, Nat.card (TateModuleLevel p M n) = (p ^ n) ^ r := by
  have h : ∃ r : ℕ, Nat.card (TateModuleLevel p M 1) = p ^ r := by
    unfold TateModuleLevel at hf ⊢
    rw [pow_one] at hf ⊢
    let A := AddSubgroup.torsionBy M (p : ℤ)
    let _ : Module (ZMod p) A := AddSubgroup.torsionBy.zmodModule
    have : Module.Finite (ZMod p) A := Module.Finite.of_finite
    exact ⟨_, (Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)).trans
      (by rw [Nat.card_zmod])⟩
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun n => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero, one_pow, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, inferInstance⟩
    have hx := AddSubgroup.torsionBy.nsmul_iff.mp x.property
    have hy := AddSubgroup.torsionBy.nsmul_iff.mp y.property
    simp only [pow_zero, one_smul] at hx hy
    exact hx.trans hy.symm
  | succ n ih => rw [card_level_succ hd, ih, hr, pow_succ, mul_pow]

variable {F : Type} [Field F] [CharZero F] (A : AbVar F)
  (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]

theorem tate_card :
    ∃ r : ℕ, ∀ n, Nat.card (TateModuleLevel p (A.Point K) n) = (p ^ n) ^ r := by
  have hp := (Fact.out : p.Prime).pos
  apply card_levels (PowAPI.surj A K hp)
  have : Finite {x : A.Point K // (p ^ 1 : ℕ) • x = 0} :=
    (PowAPI.finite A K (pow_pos hp 1)).to_subtype
  exact Finite.of_injective
    (fun x : TateModuleLevel p (A.Point K) 1 =>
      (⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩ :
        {x : A.Point K // (p ^ 1 : ℕ) • x = 0}))
    (fun _ _ e => Subtype.ext (congrArg Subtype.val e))

end
end SectionConjecture.AV
