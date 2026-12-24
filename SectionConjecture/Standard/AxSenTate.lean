import SectionConjecture.Foundations.CpExtensions
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Points of an abelian variety over `ℂ_p` fixed by the Galois group of a finite extension

Draft §2, `intnorms.tex` l.26–27 and l.443–444, lift prime-to-`p` torsion of the reduction to a
point over `L₀`. The lift over `ℂ_p` is unique, hence fixed by every automorphism of `ℂ_p` over
`L₀`; such a point is defined over `L₀`.

Searched Mathlib, TauCeti and openai/math for the Ax–Sen–Tate theorem, the Galois action on `ℂ_p`
and Galois descent of points: none has them.
-/

namespace SectionConjecture.Standard

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** (Ax–Sen–Tate, and Galois descent of points.) Let `E/k` be a finite
extension inside `ℂ_p` and `A` an abelian variety over `k`. A point `x ∈ A(ℂ_p)` fixed by every
automorphism of `ℂ_p` over `k` that preserves `O_{ℂ_p}` and fixes `E` pointwise comes from
`A(E)`.

These automorphisms include the continuous extensions of all of `Gal(\bar{ℚ}_p/E)`, so their
fixed field is `ℂ_p^{G_E} = E` (J. Tate, *p-divisible groups*, Proc. Conf. Local Fields
(Driebergen, 1966), Springer, 1967, §3.3, Theorem 1; J. Ax, *Zeros of polynomials over local
fields — the Galois action*, J. Algebra 15 (1970), 417–428). They permute the `ℂ_p`-points of
each affine open of `A` defined over `k`, so the coordinates of `x` in one containing it are
fixed, hence lie in `E`. -/
theorem exists_map_val_eq_of_forall_map_eq (E : IntermediateField k ℂ_[p])
    [FiniteDimensional k E] (A : SAV.AbVar k) (x : A.Point ℂ_[p])
    (hx : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ y, σ y ∈ PadicComplexInt p ↔ y ∈ PadicComplexInt p) →
      (∀ y ∈ E, σ y = y) → A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) x = x) :
    ∃ x' : A.Point E, A.map E.val x' = x := by
  sorry

end SectionConjecture.Standard
