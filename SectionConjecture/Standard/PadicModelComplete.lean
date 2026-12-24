import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Model completeness for finite extensions of the p-adic numbers
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Standard result.** The ring theory of a finite extension of ℚₚ is model
complete. See J. Derakhshan and A. Macintyre, *Model completeness for finitely
ramified Henselian fields valued in a ℤ-group and for pseudo-algebraically closed
fields*, Confluentes Math. 15 (2023), Theorem 1.1, doi:10.5802/cml.96. A finite
extension is complete discretely valued of mixed characteristic with finite
ramification and finite residue field. The residue field is perfect and its
theory is model complete since embeddings between its models are isomorphisms.

Searched Mathlib, openai/math and the other pinned dependencies for p-adic model
completeness, Prestel–Roquette, Derakhshan–Macintyre and quantifier elimination
for p-adically closed fields. This needs further decomposition. -/
theorem padic_model_complete (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (A B : Type) [Field A] [Field B] (hA : A ≅[Language.ring] k) (hB : B ≅[Language.ring] k)
    (i : A →+* B) : ∃ f : A ↪ₑ[Language.ring] B, ∀ a, f a = i a := by
  sorry

end SectionConjecture.Standard
