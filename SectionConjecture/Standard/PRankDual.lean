import SectionConjecture.Standard.DualAbelianVariety

/-!
# The dual abelian variety has the same `p`-rank

* `card_pTorsion_dual`: over an algebraically closed field of characteristic `p`, an abelian
  variety and its dual have the same number of `k`-points of order dividing `p`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

/-- **Standard result.** An abelian variety and its dual have the same `p`-rank. Let `A` be an
abelian variety over an algebraically closed field `k` of characteristic `p`, with dual `Aᵗ`
(given by `D`). Then `A[p](k)` and `Aᵗ[p](k)` have the same cardinality `p^f`, where `f` is the
common `p`-rank. For an ample line bundle `L` on `A`, `φ_L : A → Aᵗ` is an isogeny
(van der Geer–Moonen, *Abelian varieties*, (6.18)), and the `p`-rank is invariant under
isogeny (van der Geer–Moonen, (5.22)–(5.23)). The draft uses this at `intnorms.tex`, line 115
("Its dual also has `p`-rank zero by isogeny invariance").

Searched Mathlib, TauCeti and openai/math: openai/math proves the isogeny invariance of the
number of torsion points for the bundled abelian schemes of fixed dimension
(`Picard/Homomorphisms/OrdinaryDivision.lean`, `isogeny_torsion_card_of_finite_source`), but
has no isogeny between an abelian variety and its dual without a given polarization. -/
theorem card_pTorsion_dual (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [IsAlgClosed k] (A : AbelianScheme (Spec (.of k)))
    (D : UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) :
    Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // x ^ p = 1} =
      Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ D.abelian // x ^ p = 1} := by
  sorry

end SectionConjecture.Standard
