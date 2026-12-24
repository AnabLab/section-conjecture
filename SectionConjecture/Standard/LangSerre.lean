import SectionConjecture.AbelianVarieties.Cosets

/-!
# Lang–Serre: the Kummer image of a generating point is open

Let `P` be a point of an abelian variety `A` over a field `L` that is finitely generated over
an algebraically closed field `k` of characteristic zero. Suppose that the Zariski closure of
`P` generates `A` by differences. Then the absolute Galois group of `L` acts on the `p`-power
division points of `P` through an open subgroup of `T_p A`. This is the monodromy step of
layerfinite.tex l.41–51 (the joint monodromy has finite index in `T_p D`).
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Standard

open AV

/-- **Standard result.** Lang–Serre, in Kummer form. Let `k` be an algebraically closed field
of characteristic zero, `L/k` a finitely generated field extension, `A/k` an abelian variety,
and `P ∈ A(L)` a point whose Zariski closure `Z ⊆ A` lies in no translate of a proper abelian
subvariety. Then the image of `Gal(L̄/L)` under the Kummer map of `P` is open in `T_p A`: for
some `c`, every `p^(n+c)`-th root `Q` of `P` is carried to `Q + t` by some `σ`, for every
`t ∈ A[p^n]`.

The roots of `P` are defined over `k(Z)^sep`, and they are the fibre over the generic point of
`Z` of the pullbacks of `p^n : A → A`. So the statement says that `π₁(U) → π₁(A)` has open
image for a resolution `U → Z`. This holds because the Albanese map induces a surjection
`π₁(U) → π₁(Alb U)`: the unramified abelian covers of `U` are the pullbacks of the isogenies
onto `Alb U`, and these pullbacks are connected (S. Lang, *Abelian varieties*, Interscience,
1959, Chapter VI, Theorem 3; for curves J.-P. Serre, *Algebraic groups and class fields*,
Springer, 1988, Chapter VI, Proposition 9; these are the references of `CoverTower.nonempty`).
When `Z` generates `A`, the induced homomorphism `Alb U → A` is onto, so it has a finite
cokernel on `π₁`. The restriction from `Gal(L̄/L)` to `Gal(k(Z)‾/k(Z))` has open image, since
`L/k(Z)` is finitely generated. Over `ℂ` this is the comparison argument of the draft
(layerfinite.tex l.41–51).

Searched Mathlib, TauCeti, openai/math (only `generated_rationalBetti_h1_injective`: the
complex Betti version for OAI's `CM.AbelianVariety`, with no étale fundamental group, Tate
module or Kummer map), AINTLIB, heights, pi1, formal-schemes, belyi and this repository. None
of them states it over a general algebraically closed field or in Kummer form. -/
theorem exists_kummer_open {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L]
    [Algebra k L] (hL : (⊤ : IntermediateField k L).FG) {A : AbVar k} (P : A.Point L)
    (hP : ∀ (C : Subvariety A) (u : A.Point k),
      (∀ x : A.Point k, image x ∈ closure {image P} → x - u ∈ C.points) → A.dim ≤ C.dim)
    (p : ℕ) [Fact p.Prime] :
    ∃ c : ℕ, ∀ (n : ℕ) (Q : A.Point (AlgebraicClosure L)),
      p ^ (n + c) • Q = A.map (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) P →
      ∀ t : A.Point k, p ^ n • t = 0 →
        ∃ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L,
          A.map (σ.toAlgHom.restrictScalars k) Q = Q + A.map (Algebra.ofId k _) t := by
  sorry

end SectionConjecture.Standard
