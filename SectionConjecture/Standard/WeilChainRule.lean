import TauCeti.FieldTheory.FunctionField.Differential.Comparison

/-!
# The chain rule for Weil differentials

Let `F/k` be an algebraic function field in which `k` is algebraically closed. TauCeti attaches to
a separating element `x ∈ F` the Weil differential `dx` (`TauCeti.weilDifferentialOfSeparating`):
the cotrace to `F` of the normalized differential of `k(X)`, along `X ↦ x`. Its divisor is
`−2 (x)_∞ + Diff(F/k(x))` (`TauCeti.weilDifferentialDivisor_weilDifferentialOfSeparating`).
TauCeti also has the derivative `dy/dx` (`TauCeti.derivativeOfSeparating`), the coordinate of the
Kähler differential `dy` in the basis `dx`.

This file states the chain rule that links the two: for separating `x` and `y`,
`dy = (dy/dx) · dx` as Weil differentials. So the Weil differentials `dx` all come from one map
`Ω_F → Ω_F^{Weil}`, and the divisor of a Kähler differential such as `df/f` can be computed with
any separating element. The count of zeros of the special differential in step D3.8 of #869
(`PartI/LogDifferential.lean`) needs this.
-/

open scoped IntermediateField

namespace SectionConjecture.Standard

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Standard result.** The chain rule for Weil differentials: let `F/k` be an algebraic function
field with `k` algebraically closed in `F`, and `x`, `y` separating elements. Then the Weil
differentials attached to them satisfy `dy = (dy/dx) · dx`, where `dy/dx` is the derivative of
Kähler differentials.

H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254,
Springer, 2009, Theorem 4.3.2(a): `δ(y) = (dy/dx) · δ(x)`, where `δ(x)` is the Weil differential
of Definition 4.3.1, TauCeti's `weilDifferentialOfSeparating`. Stichtenoth assumes `k` perfect;
the statement holds over any `k` that is algebraically closed in `F`.

Searched Mathlib, openai/math and TauCeti. The TauCeti version this project uses (commit
`3bed7e3`) has the Kähler–Weil comparison for one separating element
(`TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating_D`), and its docstring says that
independence from the separating element remains to be proved. TauCeti's main branch proves
exactly this statement as `TauCeti.weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul`
(`TauCeti/FieldTheory/FunctionField/Differential/Independence.lean`, added in TauCeti PR #16370 of
2026-10-16). After a TauCeti update, this lemma follows from it. -/
theorem weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x y : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] :
    letI := TauCeti.weilDifferentialSpaceModule hF
    TauCeti.weilDifferentialOfSeparating hF hy =
      TauCeti.derivativeOfSeparating hx y • TauCeti.weilDifferentialOfSeparating hF hx := by
  sorry

end SectionConjecture.Standard
