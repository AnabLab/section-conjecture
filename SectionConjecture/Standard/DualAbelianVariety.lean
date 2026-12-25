import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualData

/-!
# Existence of the dual abelian variety

openai/math records the dual of a commutative group scheme `A` over `S` as given data,
`UnbundledDualData.Construction.UnbundledPicard.DualData A`: a smooth, proper, geometrically
connected commutative group scheme `Aᵗ` over `S` representing the fppf sheaf of homogeneous
(translation-invariant) line-bundle classes on `A`, with a Poincaré bundle on `Aᵗ × A`
normalized along both zero sections.

* `nonempty_dualData`: an abelian variety over a field has such a dual.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

/-- **Standard result.** Existence of the dual abelian variety. Let `A` be an abelian variety
over a field `k`. Then `Pic⁰_{A/k}` is represented by an abelian variety `Aᵗ`, the dual of `A`,
with a Poincaré bundle on `Aᵗ × A` rigidified along `{0} × A` and along `Aᵗ × {0}`
(van der Geer–Moonen, *Abelian varieties*, (6.18)–(6.19) and (7.7); Mumford, *Abelian
varieties*, §8, Theorem 1 and §13). The classes in `Pic⁰_{A/k}` are exactly the
translation-invariant classes, `Pic⁰_{A/k} = Ker(φ : Pic_{A/k} → Hom(A, Aᵗ))`
(van der Geer–Moonen, (7.22)), which is the homogeneous Picard sheaf that `DualData` asks
`Aᵗ` to represent.

Searched Mathlib, TauCeti and openai/math: openai/math constructs `DualData` for quotients of an
abelian scheme that already has one (`AbelianScheme/IsogenyQuotient/`), but never for an
arbitrary abelian variety. It proves the existence of a dual over any field for its other
notion of dual, `AGp.DualTheory.exists_dual` (`FunctionFieldBSD/AbelianVarieties/DualSpec.lean`,
proved in `DualProof.lean`, used in `Standard/GoodReductionDual.lean`), where `IsDual` asks for
a representative of `Pic⁰` through `PicCore.RepresentsZero`. Nothing compares that Picard
functor with the homogeneous Picard sheaf that `DualData` uses, so it gives no `DualData`. -/
theorem nonempty_dualData (k : Type) [Field k] (A : AbelianScheme (Spec (.of k))) :
    Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) := by
  sorry

end SectionConjecture.Standard
