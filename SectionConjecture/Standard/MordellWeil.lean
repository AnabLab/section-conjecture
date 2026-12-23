import SectionConjecture.Curves.DivisorClasses

/-!
# The Mordell–Weil theorem for divisor classes of curves over number fields

Draft Cor 9.4 (`cor:full`), last sentence, uses "the finitely generated Mordell–Weil group".
-/

namespace SectionConjecture

/-- **Standard result.** *Mordell–Weil theorem (Weil's form for curves).* For a curve over a
number field `K`, the group `Pic⁰(F/K)` of degree-zero divisors defined over `K`, modulo
principal divisors, is finitely generated.

References: A. Weil, *L'arithmétique sur les courbes algébriques*, Acta Math. 52 (1929),
281–315 (the finiteness theorem for divisor classes of degree zero). Equivalently, by the
Mordell–Weil theorem for abelian varieties (S. Lang, *Fundamentals of Diophantine Geometry*,
Springer 1983, Ch. 6, Thm. 1.1; M. Hindry and J. Silverman, *Diophantine Geometry*, GTM 201,
Part C), since `Pic⁰(F/K)` is a subgroup of the group `J(K)` of rational points of the
Jacobian (J. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer 1986, §1; equal
if `F/K` has a rational place).

Searched for a Lean proof: openai/math proves Mordell–Weil for its abelian varieties
(`SAV.mordellWeil`, `ShaAV/Finiteness.lean`), but no dependency constructs the Jacobian of a
function field with `Pic⁰(F/K) ↪ J(K)` (see `ClassicalInputs.jacobians` and issue #32).
lana-agents `curves-jacobian` proves the weaker `⋂_N N · J(K) = 0` over number fields for its
scheme-theoretic Jacobian (`CurvesJacobian.Kummer.jacDivFree_numberField`), at Lean v4.32.0
and with a large dependency closure. TauCeti has only the genus-one case
(`SchemeWeilDivisor.degreeOneEquivPicZero`), and `belyi` has no divisor class groups. -/
theorem Divisor.fg_pic0 (K : Type) [Field K] [NumberField K] (F : Type) [Field F]
    [Algebra K F] (hF : IsCurveFunctionField K F) : AddGroup.FG (Divisor.Pic0 K F) := by
  sorry

end SectionConjecture
