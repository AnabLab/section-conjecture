import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.PartI.Defect

/-!
# The rank of the Tate module of an abelian variety

Item A6 of the Theorem 5.1 work list (#557). Theorem 5.1 (`thm:metrotower`, splitglobal.tex
l.50–53) uses `T = T_p J_X`, a free `ℤ_p`-module of rank `2g`, with `T/p^nT` the deck group
`J_X[p^n]` of `C_n`. The Tate module with its continuous Galois action is
`Standard.integralTateRep` (`Standard/TateLogarithms.lean`); `AV.tate_card` gives the cardinality
of its levels for some exponent. This file states that the exponent is twice the dimension.
-/

namespace SectionConjecture.Standard

open SAV TauCeti

variable {F : Type} [Field F] [CharZero F] (A : SAV.AbVar F)
  (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime]

/-- **Standard result.** Over an algebraically closed field of characteristic zero, the
`p^n`-torsion of an abelian variety of dimension `g` has `p^{2gn}` points. D. Mumford,
*Abelian Varieties*, 2nd ed., Oxford University Press, 1974, §4, Application 2;
J. S. Milne, *Abelian Varieties* (in *Arithmetic Geometry*, Springer, 1986),
Theorem 8.2 and Remark 8.4.

Searched Mathlib, TauCeti and openai/math: `AV.tate_card` (from openai/math's `PowAPI`) gives
`p^{nr}` for some `r`; openai/math's `SAV.Torus` results concern complex tori, not `SAV.AbVar`. -/
theorem card_tateModuleLevel_eq :
    ∀ n, Nat.card (TateModuleLevel p (A.Point K) n) = (p ^ n) ^ (2 * A.dimNat) := by
  sorry

end SectionConjecture.Standard
