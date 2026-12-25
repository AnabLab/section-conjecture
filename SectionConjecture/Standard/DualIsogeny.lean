import SectionConjecture.Standard.DualAbelianVariety

/-!
# An abelian variety is isogenous to its dual

* `exists_isogeny_dualData`: an abelian variety `A` over a field admits an isogeny to its dual
  `Aᵗ`, given by `DualData`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

/-- **Standard result.** An abelian variety is isogenous to its dual. Let `A` be an abelian
variety over a field `k`, with dual `Aᵗ` (given by `D`). Then there is a homomorphism
`A → Aᵗ` that is finite and surjective: for an ample line bundle `L` on `A`, the map
`φ_L : A → Aᵗ`, `x ↦ [t_x^* L ⊗ L⁻¹]`, is an isogeny with kernel `K(L)`
(van der Geer–Moonen, *Abelian varieties*, (6.18); Mumford, *Abelian varieties*, §8,
Theorem 1). Abelian varieties are projective (van der Geer–Moonen,
(2.25)), so `L` exists.

Searched Mathlib, TauCeti and openai/math. openai/math proves this for its own duals,
`AGp.DualTheory.isogenous` (`FunctionFieldBSD/AbelianVarieties/DualSpec.lean`, proved in
`DualProof.lean`), where `IsDual` asks `Aᵗ` to represent `Pic⁰` through `PicCore.RepresentsZero`.
The project uses it in `Standard/GoodReductionDual.lean`. Nothing identifies those duals with
`DualData`, whose `Aᵗ` represents the homogeneous Picard sheaf of
`Picard/Homomorphisms/UnbundledHomogeneous.lean`, so it does not apply here. The polarizations of
`Picard/Homomorphisms/Polarizations.lean` contain such an isogeny, but openai/math does not
construct one for an arbitrary abelian variety. -/
theorem exists_isogeny_dualData (k : Type) [Field k] (A : AbelianScheme (Spec (.of k)))
    (D : UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) :
    ∃ f : A.toOver ⟶ D.abelian, IsMonHom f ∧ IsFinite f.left ∧ Surjective f.left := by
  sorry

end SectionConjecture.Standard
