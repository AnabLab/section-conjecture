import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# Division rings of right fractions of right Noetherian domains

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.257–258) uses the Ore division ring `D`
of the Iwasawa algebra of a uniform group, a left and right Noetherian domain.
-/

namespace SectionConjecture.Standard

universe u

open OreLocalization nonZeroDivisors

/-- **Standard result.** A right Noetherian domain embeds in a division ring all of whose
elements are right fractions `a b⁻¹`. By Ore's theorem a domain has a division ring of
right fractions if and only if it satisfies the right Ore condition, and every right
Noetherian domain does. See K. R. Goodearl and R. B. Warfield, *An Introduction to
Noncommutative Noetherian Rings*, 2nd ed. (2004), Corollary 6.7 and Theorem 6.8, or
McConnell and Robson, *Noncommutative Noetherian Rings* (1987), 2.1.15 and 2.1.12.
Right ideals of `R` are the left ideals of `Rᵐᵒᵖ`, so right Noetherian is
`IsNoetherianRing Rᵐᵒᵖ`.

Proof: from Mathlib's `nonempty_oreSet_of_strongRankCondition` (a domain with the strong rank
condition satisfies the left Ore condition) and `IsNoetherianRing.strongRankCondition`, applied
to `Rᵐᵒᵖ`. `D` is the opposite of the Ore localization of `Rᵐᵒᵖ` at its nonzero elements, whose
left fractions `s⁻¹ r` are right fractions in `R`. -/
theorem exists_divisionRing_rightFractions (R : Type u) [Ring R] [IsDomain R]
    [IsNoetherianRing Rᵐᵒᵖ] :
    ∃ (D : Type u) (_ : DivisionRing D) (e : R →+* D), Function.Injective e ∧
      ∀ x : D, ∃ a b : R, b ≠ 0 ∧ x = e a * (e b)⁻¹ := by
  obtain ⟨_⟩ := nonempty_oreSet_of_strongRankCondition (R := Rᵐᵒᵖ)
  have hinj : Function.Injective (numeratorHom : Rᵐᵒᵖ → Rᵐᵒᵖ[(Rᵐᵒᵖ)⁰⁻¹]) :=
    numeratorHom_inj fun s hs y hy ↦ (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hs)
  refine ⟨(Rᵐᵒᵖ[(Rᵐᵒᵖ)⁰⁻¹])ᵐᵒᵖ, inferInstance,
    (RingHom.op numeratorRingHom).comp (RingEquiv.opOp R).toRingHom, ?_, ?_⟩
  · intro a b h
    simpa using hinj (MulOpposite.op_injective h)
  · intro x
    induction x using MulOpposite.rec' with | h y => ?_
    induction y using OreLocalization.ind with | _ r s => ?_
    refine ⟨r.unop, (s : Rᵐᵒᵖ).unop, by simp [nonZeroDivisors.ne_zero s.2], ?_⟩
    have hs : (numeratorHom (s : Rᵐᵒᵖ) : Rᵐᵒᵖ[(Rᵐᵒᵖ)⁰⁻¹]) ≠ 0 := by
      rw [← map_zero (numeratorRingHom (S := (Rᵐᵒᵖ)⁰))]
      exact hinj.ne (nonZeroDivisors.ne_zero s.2)
    have key : r /ₒ s = (numeratorHom (s : Rᵐᵒᵖ))⁻¹ * numeratorHom r := by
      rw [eq_inv_mul_iff_mul_eq₀ hs, numeratorHom_apply, numeratorHom_apply,
        OreLocalization.mul_cancel]
    simp [key]

end SectionConjecture.Standard
