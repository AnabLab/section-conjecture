import SectionConjecture.Standard.LangSerreKummer.Generation
import SectionConjecture.Standard.LangSerreKummer.OpenImage

/-!
# The Kummer image of a nondegenerate point over a function field (Lang–Serre)

Over an algebraically closed field `k` of characteristic zero, let `P` be a point of an abelian
variety `A` with values in a finitely generated extension `L/k`. Suppose `P` lies in no translate
of a proper abelian subvariety by a `k`-point. Then the Kummer image of `Gal(L̄/L)` is open in
`T_p A`. It is used for (eq:lonesep) in layerfinite.tex l.53–60
(`PartI.exists_kummer_separation`).

We prove the open image directly. By taking independent differences one reaches
a generic point with smaller Kummer image. The power needed to fix its field of
definition is bounded using a transcendence basis, independently of the level.
-/

open SAV

namespace SectionConjecture.Standard

open AV

/-- **Standard result.** (Lang–Serre, Kummer form.) Let `k` be an algebraically closed field of
characteristic zero and `L/k` a finitely generated extension. Let `P ∈ A(L)` be a point of an
abelian variety over `k` that lies in no translate `x + B(L)`, `x ∈ A(k)`, of a proper abelian
subvariety `B` (equivalently `P ∉ A(k) + B(L)` for every proper `B`: the Zariski closure of `P`
generates `A` up to translation). Then the image of `Gal(L̄/L)` under the Kummer map of `P` is
open in `T_p A`. Stated level by level with a uniform exponent `c`, which is equivalent because
the Kummer image is closed and `T_p A → A[p^n]` is onto: `Gal(L̄/L)` moves every `p^n`-th root
`Q` of `P` by every element of `p^c A[p^n]`.

The geometric input is that `π₁(U) → π₁(A)` has open image for a smooth model `U` of the
Zariski closure of `P` (after a finite extension of its function field to the algebraic closure
of `k(P)` in `L`, which is finite over `k(P)`). The map `π₁(U)^{ab} → T(Alb U)` is onto, because
the pullback of a connected isogeny onto `Alb U` is connected (S. Lang, *Abelian varieties*,
Interscience, 1959, Chapter VI, §3, Theorem 3; for curves J.-P. Serre, *Algebraic groups and
class fields*, Springer, 1988, Chapter VI, Proposition 9). The induced map `Alb U → A` is
surjective, because the differences of points of `U` generate `A` (Lang, op. cit., Chapter II,
§3, and Chapter VI, §1), so `T_p(Alb U) → T_p A` has finite cokernel.

Searched Mathlib, TauCeti, openai/math, AINTLIB, heights, pi1, formal-schemes, belyi and this
repository. None has the Kummer map of an abelian variety over a function field, the
surjectivity of `π₁` onto the Albanese, or openness of a Kummer image over a general
algebraically closed field. -/
theorem exists_kummer_image_open {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L]
    [Algebra k L] (hL : (⊤ : IntermediateField k L).FG) {A : AbVar k} (P : A.Point L)
    (hP : ∀ (B : Subvariety A) (x : A.Point k),
      image (P - A.map (Algebra.ofId k L) x) ∈ B.carrier → A.dim ≤ B.dim)
    (p : ℕ) [Fact p.Prime] :
    ∃ c : ℕ, ∀ (n : ℕ) (Q : A.Point (AlgebraicClosure L)),
      p ^ n • Q = A.map (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) P →
      ∀ t : A.Point k, p ^ n • t = 0 →
        ∃ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
          A.map (σ.toAlgHom.restrictScalars k) Q =
            Q + A.map (Algebra.ofId k (AlgebraicClosure L)) (p ^ c • t) := by
  obtain ⟨M, _, _, hM, y, h, hy⟩ := KummerImage.exists_generic hL P hP
  exact h.openAt (KummerImage.openAt_of_generic hM y hy p)

end SectionConjecture.Standard
