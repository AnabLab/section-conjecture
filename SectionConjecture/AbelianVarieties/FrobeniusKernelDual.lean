import SectionConjecture.Standard.DualIsogeny
import SectionConjecture.Standard.FrobeniusPTorsion
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledIsogenyCount

/-!
# Points killed by `F^N` are killed by `p^(N-1)`, from the dual

Draft §2, proof of Lemma 2.2 (`intnorms.tex`, lines 113–122). Let `A` be an abelian variety
over an algebraically closed field `k` of characteristic `p`, with dual `Aᵗ`. If some iterated
relative Frobenius `F^N` kills `Aᵗ[p]`, then `F^N = ψ ∘ [p]` on `Aᵗ`. Dualizing, with
Frobenius–Verschiebung duality, gives `[p^N] = V^N F^N = [p] ψᵗ F^N` on `A`, and cancelling `[p]`
gives `[p^(N-1)] = ψᵗ F^N`. So every point of `A` killed by `F^N` is killed by `p^(N-1)`.

As in `Standard/FrobeniusPTorsion.lean`, "killed by `F^N`" is stated through the absolute
Frobenius (`Standard.absoluteFrobeniusPow`): `x ≫ Frob^N = 1 ≫ Frob^N`.

The file also imports the standard results and the isogeny count of openai/math
(`UnbundledIsogenyCount`) that `Standard.exists_iterateVerschiebung_eq_one` combines with this
step.
-/

noncomputable section

-- Keep the original inference of morphism types when importing the group scheme lemmas.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.AV

/-- If an iterated Frobenius `F^N` kills the `p`-torsion of the dual `Aᵗ` (given by
`D`), then every point of `A` killed by `F^N` is killed by `p^(N-1)`. Draft, proof of Lemma 2.2
(`intnorms.tex`, lines 117–122): from `F^N = ψ ∘ [p]` on `Aᵗ`, dualizing and using
Frobenius–Verschiebung duality (`intnorms.tex`, line 119, citing Mumford, *Abelian varieties*,
§15; van der Geer–Moonen, *Abelian varieties*, (7.34), with `Ker(f)ᴰ ≅ Ker(fᵗ)` (7.5) and
biduality (7.9)) gives `[p^N] = [p] ψᵗ F^N`; cancelling `[p]` (a homomorphism from an abelian
variety to the finite group scheme `A[p]` is zero) gives `[p^(N-1)] = ψᵗ F^N`.
This needs further decomposition. -/
theorem pow_eq_one_of_absoluteFrobenius_pow_of_dual (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [IsAlgClosed k] (A : AbelianScheme (Spec (.of k)))
    (D : UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) (N : ℕ)
    (hD : ∀ (T : Over (Spec (.of k))) (y : T ⟶ D.abelian), y ^ p = 1 →
      y.left ≫ Standard.absoluteFrobeniusPow p k D.abelian N =
        (1 : T ⟶ D.abelian).left ≫ Standard.absoluteFrobeniusPow p k D.abelian N)
    (T : Over (Spec (.of k))) (x : T ⟶ A.toOver)
    (hx : x.left ≫ Standard.absoluteFrobeniusPow p k A.toOver N =
      (1 : T ⟶ A.toOver).left ≫ Standard.absoluteFrobeniusPow p k A.toOver N) :
    x ^ (p ^ (N - 1)) = 1 := by
  sorry

end SectionConjecture.AV
