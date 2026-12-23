import SectionConjecture.Masser.S5.Coordinates.Coords

/-!
# S5b. Algebraically independent affine coordinates (Noether normalization)

For every integer linear form `ℓ₀` not vanishing identically on an embedded abelian
variety of dimension `g` there are integer linear forms `ℓ₁, …, ℓ_g` such that
`ℓ₁/ℓ₀, …, ℓ_g/ℓ₀` are algebraically independent functions on it (`ℓ₀` is given because
the denominator in Masser's Lemma 11 depends on `P`) (Masser 1984,
§2 before the Proposition, and §4 after Lemma 11: "without loss of generality we may
suppose that `f₁, …, f_g` are algebraically independent"). Graded Noether normalization
with integer (generic) coefficients; Hartshorne I Ex. 1.10 / Eisenbud Thm 13.3; uses
`Uniformization.g_eq` and S6a.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

theorem exists_independent_coords (E : ProjGroup σ) (hE : E.IsAbelian) (U : Uniformization E)
    (ℓ₀ : σ → ℤ) (hℓ₀ : ∃ x : E.G, PS.lin ℓ₀ (E.ι x) ≠ 0) :
    ∃ ℓ : Fin U.g → σ → ℤ, ∀ Q : MvPolynomial (Fin U.g) ℂ, Q ≠ 0 →
      ∃ x : E.G, PS.lin ℓ₀ (E.ι x) ≠ 0 ∧
        MvPolynomial.eval (fun i => PS.lin (ℓ i) (E.ι x) / PS.lin ℓ₀ (E.ι x)) Q ≠ 0 :=
  S5b.exists_independent_coords E hE U ℓ₀ hℓ₀

end SectionConjecture.Masser
