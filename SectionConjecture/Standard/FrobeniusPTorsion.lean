import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Frobenius
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Affine

/-!
# Frobenius is nilpotent on the `p`-torsion of an abelian variety of `p`-rank zero

For a scheme `X` over a field `k` of characteristic `p`, write `Frob_X` for its absolute
Frobenius (`Frobenius.Construction.absoluteFrobenius`). If `k` is perfect, the projection
`X^{(p^N)} → X` is an isomorphism of schemes and composes with the iterated relative Frobenius
`F^N : X → X^{(p^N)}` to `Frob_X^N`. So a point `x` of a `k`-group scheme `X` is killed by `F^N`
exactly when `x ≫ Frob_X^N = 1 ≫ Frob_X^N`; on coordinate rings, the `p^N`-th powers of
functions vanishing at the origin pull back to zero.

* `absoluteFrobeniusPow`: the iterated absolute Frobenius `Frob_X^N`.
* `exists_absoluteFrobeniusPow_kills_pTorsion`: if `A` has `p`-rank `0`, some `F^N` with
  `N ≥ 1` kills the `p`-torsion of `A`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

/-- The `N`-th power `Frob_X^N` of the absolute Frobenius of a scheme `X` over a field `k` of
characteristic `p`. -/
def absoluteFrobeniusPow (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (X : Over (Spec (.of k))) (N : ℕ) : X.left ⟶ X.left :=
  (show End X.left from Frobenius.Construction.absoluteFrobenius p Fact.out X.left
    (Frobenius.Construction.prime_eq_zero_of_map p
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) X.hom)) ^ N

/-- **Standard result.** Frobenius is nilpotent on the `p`-torsion of an abelian variety of
`p`-rank zero. Let `A` be an abelian variety over an algebraically closed field `k` of
characteristic `p` with no nonzero `k`-point of order `p`. Then some iterated relative Frobenius
`F^N`, `N ≥ 1`, kills the `p`-torsion subgroup scheme `A[p]`, tested on points with values in
every `k`-scheme `T` and stated through the absolute Frobenius of `A` (see the module docstring).

Proof: `A[p]` is a finite group scheme ((5.20)–(5.22)) with `A[p](k) = 0`, so it is connected
(van der Geer–Moonen, *Abelian varieties*, (4.45)); its rank is a power `p^n` ((4.47)), and the
augmentation ideal `I` of its coordinate ring satisfies `I^(p^n) = 0` (Exercise (4.4)(ii)).
Hence `F^n` kills `A[p]`. The draft uses this at `intnorms.tex`, lines 115–117, for the dual of
the special fibre.

Searched Mathlib, TauCeti and openai/math: openai/math has the relative Frobenius of a
`k`-scheme and its finiteness, flatness and degree for smooth group schemes, and the
nilpotence of augmentation ideals of local finite algebras
(`GroupSchemes/LocalObstruction.lean`), but no connectedness of `A[p]` and no nilpotence of
Frobenius on it. -/
theorem exists_absoluteFrobeniusPow_kills_pTorsion (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (A : AbelianScheme (Spec (.of k)))
    (hA : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, x ^ p = 1 → x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (.of k))) (y : T ⟶ A.toOver), y ^ p = 1 →
      y.left ≫ absoluteFrobeniusPow p k A.toOver N =
        (1 : T ⟶ A.toOver).left ≫ absoluteFrobeniusPow p k A.toOver N := by
  sorry

end SectionConjecture.Standard
