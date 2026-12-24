import SectionConjecture.Foundations.Jacobian
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Manin–Mumford for a curve in its Jacobian (Raynaud)

A curve of genus at least two over an algebraically closed field of characteristic zero has only
finitely many points that the Abel–Jacobi embedding sends to torsion points of the Jacobian.
Used for the finiteness of the torsion points `𝒯` of draft §2 (`intnorms.tex` l.17–21,
`LocalCover.finite_torsionPoints`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.Standard

/-- **Standard result.** M. Raynaud, *Courbes sur une variété abélienne et points de torsion*,
Invent. Math. 71 (1983), 207–234, Théorème I, proved in §7 (see §7.0) for a proper integral
non-elliptic curve immersed in an abelian variety over any algebraically closed field of
characteristic zero: only finitely many points of the curve map to torsion points.

Here the curve is `X_L`, for a curve `X` over `K` and an algebraically closed field `L` over
`k ⊇ K`, embedded by the Abel–Jacobi map `ι : X_k → J_k` based at `z ∈ X(k)`, and the points are
the `L`-points `x` of `X_k` with `ι(x)` of finite order in `J(L)`. The Albanese variety of a
curve is its Jacobian, of dimension the genus `g`; `2 ≤ dim J` says `g ≥ 2`, so `X_L` is not
elliptic. For `g > 0` the Abel–Jacobi map is a closed immersion (J. S. Milne, *Abelian
Varieties*, v2.0 (2008), Part III, Proposition 2.3), and so is its base change to `L`.

Searched Mathlib, TauCeti, openai/math and this repository for Manin–Mumford, Raynaud and
torsion points on curves: nothing is there. -/
theorem finite_isOfFinOrder_abelJacobi {K : Type} [Field K] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (hg : 2 ≤ 𝒥.J.dim) {k : Type} [Field k] [Algebra K k] [CharZero k]
    (z : X.Point k) (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] :
    {x : SAV.spec k L ⟶ X.baseChange k | IsOfFinOrder (x ≫ 𝒥.abelJacobi k z)}.Finite := by
  sorry

end SectionConjecture.Standard
