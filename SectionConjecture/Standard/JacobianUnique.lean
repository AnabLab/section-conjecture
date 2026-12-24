import SectionConjecture.Foundations.Jacobian

/-!
# Uniqueness of the Jacobian

`JacobianData K X` characterizes the Jacobian of `X` by the Albanese property of its
Abel–Jacobi maps over every field with a point, without a `K`-rational point. The abelian
variety is unique up to isomorphism, and depends on `X` only up to isomorphism. The choice of
`p` in §5 (`splitglobal.tex` l.24–28) asks for conditions on the Jacobian, and this shows that
they don't depend on the chosen Jacobian.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

/-- **Standard result.** The Jacobian of a smooth projective geometrically integral curve is
unique up to isomorphism over `K`: if `X ≅ X'` and `D`, `D'` are Jacobians of `X` and `X'`
in the sense of `JacobianData`, then `D.J ≅ D'.J`. Over the function field `L = K(X)` the
curve has its generic point, so both `D.J_L` and `D'.J_L` are Albanese varieties of the
pointed curve `X_L` and are isomorphic. Since `L/K` is regular, the isomorphism and its inverse
descend to `K` (Chow: `Hom_K(A, B) = Hom_L(A_L, B_L)` for a regular extension `L/K`).
J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer, 1986, §1 and §6;
B. Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52
(2006), Theorem 3.19. -/
theorem nonempty_iso_jacobianData {K : Type} [Field K] {X X' : SmoothProjCurve K}
    (e : X.toOver ≅ X'.toOver) (D : JacobianData K X) (D' : JacobianData K X') :
    Nonempty (D.J ≅ D'.J) := by
  sorry

end SectionConjecture.Standard
