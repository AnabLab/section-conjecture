import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.NumberTheory.Padics.Complex

/-!
# Ax–Sen–Tate for points

Draft §4, `splitlocal.tex` l.354–356: "The resulting point is `k`-rational". A point over `ℂ_p`
fixed by the continuous automorphisms of `ℂ_p/k` is defined over `k`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Standard result.** (Ax–Sen–Tate, for points). Let `k/ℚ_p` be finite, `k ⊆ ℂ_p`, and `X` a
`k`-scheme. A point `P ∈ X(ℂ_p)` fixed by every isometric (equivalently continuous) automorphism
of `ℂ_p/k` comes from a point of `X(k)`.

The isometric automorphisms of `ℂ_p/k` are the continuous extensions of `Gal(k̄/k)`, whose fixed
field is `k`: J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen 1966), §3.3,
Theorem 1; S. Sen, *On automorphisms of local fields*, Ann. of Math. 90 (1969); J. Ax, *Zeros of
polynomials over local fields — the Galois action*, J. Algebra 15 (1970). For points: `P`
corresponds to a point `x ∈ X` and an embedding `κ(x) → ℂ_p` over `k` (Mathlib's
`Scheme.SpecToEquivOfField`); it is fixed
by `σ` exactly when its image is, so the image lies in `k`, and `P` factors through `Spec k`.

Searched Mathlib, TauCeti and openai/math: none has the Ax–Sen–Tate theorem. -/
theorem Standard.exists_comp_eq_of_isometric_fixed [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (X : Over (Spec (.of k))) (P : SAV.spec k ℂ_[p] ⟶ X)
    (hP : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) →
      SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ P = P) :
    ∃ Q : SAV.spec k k ⟶ X, SAV.specMap (Algebra.ofId k ℂ_[p]) ≫ Q = P := by
  sorry

end SectionConjecture
