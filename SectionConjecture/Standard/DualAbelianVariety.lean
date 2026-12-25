import SectionConjecture.AbelianVarieties.HomogeneousNeutral
import SectionConjecture.AbelianVarieties.PoincareRepresentable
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

Proof: from `AV.Bridge.nonempty_dualData_of_neutral` and
`AV.Bridge.neutral_of_isHomogeneousPicardClass`. -/
theorem nonempty_dualData (k : Type) [Field k] (A : AbelianScheme (Spec (.of k))) :
    Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData A.toOver) := by
  exact AV.Bridge.nonempty_dualData_of_neutral
    (fun _ hG _ c hc => AV.Bridge.neutral_of_isHomogeneousPicardClass hG c hc) A

end SectionConjecture.Standard
