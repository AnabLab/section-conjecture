import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.PartI.Defect

/-!
# The dimension of the Jacobian of a curve

Used for Theorem 5.1 (`thm:metrotower`, splitglobal.tex l.50–53), where `T = T_p J_X` is free
of rank `2g` over `ℤ_p`: the rank of `T_p A` is `2 dim A` (`card_tateModuleLevel_eq`), and
`dim J_X = g`. This file states the second fact for the Jacobian `IsCurveFunctionField.jacobian`
of a curve function field.
-/

namespace SectionConjecture.Standard

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- **Standard result.** The Jacobian `J_X` of the curve `X` with function field `F/K`
(`IsCurveFunctionField.jacobian`, the Albanese variety of `X` with any base point over an
extension) has dimension the genus `g` of `F/K`. J. S. Milne, *Jacobian varieties*, in
*Arithmetic Geometry* (Storrs, 1984), Springer, 1986, Proposition 2.1 and Proposition 6.1
(`J = Pic⁰_X`, with tangent space `H¹(X, 𝒪_X)` of dimension `g`), and J.-P. Serre,
*Algebraic groups and class fields*, Springer, 1988, Chapter V, §11. Over a perfect field the
genus does not change under the extension to `K̄`, as `K` is algebraically closed in `F`
(H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, Theorem
3.6.3).

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies for the dimension of
a Jacobian or of `Pic⁰`: none relates it to the genus. -/
theorem dimNat_jacobian_eq_genus_of_isCurveFunctionField (hF : IsCurveFunctionField K F) :
    hF.jacobian.dimNat = genus K F := by
  sorry

end SectionConjecture.Standard
