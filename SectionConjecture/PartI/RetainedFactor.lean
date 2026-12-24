import SectionConjecture.PartI.MetroTower
import SectionConjecture.Foundations.AbelianImage
import SectionConjecture.Foundations.GaloisDescentEnd

/-!
# The factors `F_n` exist (draft §5, splitglobal.tex l.47–57)

Theorem 5.1 (`metrotower`) takes the factor `F_n` of `J_n` as a parameter: an abelian variety
over `K` with `a : J_n → F_n` surjective, `i : F_n → J_n` a closed immersion, and
`(a ≫ i)_{K̄} = E_n`, the retained endomorphism `CoverTower.retainedEnd` over `K̄`. Here we state
that it exists when `ℋ` is `G_K`-stable. The proof of #595 (`exists_omissionLevels_of_nondegenerate`)
applies Theorem 5.1 and needs this; every use of Theorem 5.1 does.

The draft (splitglobal.tex l.53–56): "The set is stable under `G_K` and unit powers, so the sum of
the character idempotents is rational and the resulting endomorphism up to isogeny descends."
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

open AbelianVariety in
/-- **The factor `F_n` exists** (splitglobal.tex l.47–57). Let `ℋ` be a `G_K`-stable set of
submodules of `T = T_p J_X`. Then the retained endomorphism `E_n` of `J_{n,K̄}` is the base change
of `i ∘ a` for an abelian variety `F_n` over `K` with `a : J_n → F_n` surjective and
`i : F_n → J_n` a closed immersion.

Proof sketch.
* The deck transformations `τ_n(t)` and `T_n` are defined over a finite Galois extension `L/K`.
  Galois conjugation acts on them through the Galois action on `T_n = J_X[p^n]`:
  `σ τ_n(t) σ⁻¹ = τ_n(σ t)`. This holds because `σ φ_n - φ_n` is constant, and `φ_n ∘ τ_n(t) = φ_n + t`.
* `ℋ`, and `T` itself, are `G_K`-stable, so `levelSubgroups ℋ n` is too. Hence so is the set of
  retained kernels, and `retainedNum` is fixed by `Gal(L/K)`.
* By `existsUnique_baseChange_eq_groupRingAction` (`Foundations/GaloisDescentEnd.lean`), its
  image `E_n` is the base change of an endomorphism `e` of `J_n` over `K`.
* `retainedNum` is `|T_n|` times an idempotent, so `e² = |T_n| e` (base change is injective on
  homomorphisms). `AbelianVariety.exists_factor_of_mul_self` (#582) then gives `F_n`, `a` and `i`.

Finiteness of `ℋ` is not needed. -/
theorem CoverTower.exists_retainedFactor [NumberField K] {f : GK K F → Pi1 K F} {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower f p) (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ) (n : ℕ) :
    ∃ (Fn : AbelianVariety K) (a : (𝒞.𝒥 n).J ⟶ Fn) (i : Fn ⟶ (𝒞.𝒥 n).J),
      AlgebraicGeometry.Surjective (Hom.toOverHom a).left ∧
      IsClosedImmersion (Hom.toOverHom i).left ∧
      Hom.baseChange (a ≫ i) K̄ = End.toHom (𝒞.retainedEnd ℋ n) := by
  sorry

end SectionConjecture

end
