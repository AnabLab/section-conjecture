import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Division rings of right fractions of right Noetherian domains

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.257–258) uses the Ore division ring `D`
of the Iwasawa algebra of a uniform group, a left and right Noetherian domain.
-/

namespace SectionConjecture.Standard

universe u

/-- **Standard result.** A right Noetherian domain embeds in a division ring all of whose
elements are right fractions `a b⁻¹`. By Ore's theorem a domain has a division ring of
right fractions if and only if it satisfies the right Ore condition, and every right
Noetherian domain does. See K. R. Goodearl and R. B. Warfield, *An Introduction to
Noncommutative Noetherian Rings*, 2nd ed. (2004), Corollary 6.7 and Theorem 6.8, or
McConnell and Robson, *Noncommutative Noetherian Rings* (1987), 2.1.15 and 2.1.12.
Right ideals of `R` are the left ideals of `Rᵐᵒᵖ`, so right Noetherian is
`IsNoetherianRing Rᵐᵒᵖ`. Mathlib's `OreLocalization` builds the division ring from an
`OreSet`, but has no proof that a Noetherian domain satisfies the Ore condition; nothing in
the pinned TauCeti or OAI sources proves it either. -/
theorem exists_divisionRing_rightFractions (R : Type u) [Ring R] [IsDomain R]
    [IsNoetherianRing Rᵐᵒᵖ] :
    ∃ (D : Type u) (_ : DivisionRing D) (e : R →+* D), Function.Injective e ∧
      ∀ x : D, ∃ a b : R, b ≠ 0 ∧ x = e a * (e b)⁻¹ := by
  sorry

end SectionConjecture.Standard
