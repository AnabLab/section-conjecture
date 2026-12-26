import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Transitivity
import SectionConjecture.Standard.HasseNormFunctionField.Numbering

/-!
# The factor set of a cyclic extension

Tate, *Global class field theory*, §9.6. The factor set of a scalar
takes that value at a carry and one elsewhere. Multiplication down
the generator column of a coboundary gives the field norm.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

noncomputable section

open Finset

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A nonvanishing multiplicative Galois 2-cocycle. -/
structure FactorSet (K L : Type) [Field K] [Field L] [Algebra K L] where
  val : Gal(L/K) → Gal(L/K) → L
  ne : ∀ g h, val g h ≠ 0
  law : ∀ g h i, val g h * val (g * h) i = g (val h i) * val g (h * i)

/-- Triviality in the relative Brauer group, in cochain form. -/
def FactorSet.Splits (f : FactorSet K L) : Prop :=
  ∃ b : Gal(L/K) → L, (∀ g, b g ≠ 0) ∧
    ∀ g h, b g * g (b h) = f.val g h * b (g * h)

namespace Numbering

variable (u : Numbering Gal(L/K)) {a : K}

/-- The factor set for the parameter a and the generator of u. -/
def factor (ha : a ≠ 0) : FactorSet K L where
  val g h := algebraMap K L a ^ u.carry g h
  ne g h := pow_ne_zero _ ((map_ne_zero _).mpr ha)
  law g h i := by
    rw [map_pow, AlgEquiv.commutes, ← pow_add, ← pow_add, carry_add]

variable [FiniteDimensional K L] [IsGalois K L]

theorem order_gen : orderOf u.gen = Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank]
  apply orderOf_eq_card_of_forall_mem_zpowers
  intro g
  refine ⟨u.index g, ?_⟩
  change u.gen ^ (u.index g : ℤ) = g
  rw [zpow_natCast, u.pow]

theorem norm_of_splits (ha : a ≠ 0) (hs : (u.factor ha).Splits) :
    ∃ z : L, Algebra.norm K z = a := by
  classical
  by_cases ht : 1 < orderOf u.gen
  · obtain ⟨b, hb, eqn⟩ := hs
    have hcol : ∏ g, (u.factor ha).val g u.gen = algebraMap K L a := by
      simp only [factor, u.carry_gen ht]
      simp
    have he := Finset.prod_congr (s₁ := univ) (s₂ := univ) rfl
      (fun g _ => eqn g u.gen)
    rw [prod_mul_distrib, prod_mul_distrib, hcol, ← Algebra.norm_eq_prod_automorphisms,
      show (∏ g, b (g * u.gen)) = ∏ g, b g from Equiv.prod_comp (Equiv.mulRight u.gen) b,
      mul_comm (algebraMap K L a)] at he
    exact ⟨b u.gen, (algebraMap K L).injective
      (mul_left_cancel₀ (prod_ne_zero_iff.mpr fun g _ => hb g) he)⟩
  · have hone : Module.finrank K L = 1 := by
      rw [← u.order_gen]
      have := u.lt u.gen
      omega
    exact ⟨algebraMap K L a, by rw [Algebra.norm_algebraMap, hone, pow_one]⟩

end Numbering

end
end SectionConjecture.Standard.HasseNorm
