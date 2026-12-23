import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SectionConjecture.Standard.PolynomialTransfer

/-!
# Elementary extensions detected by Galois restriction
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Standard result.** The relative Galois characterization of p-adically
closed fields, J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Fact 2.2 (p. 9), for finite extensions
of the p-adic numbers. If restriction of absolute Galois groups is
bijective, the inclusion is elementary in the language of rings.

Searched Mathlib, openai/math and the other pinned dependencies for
the relative Galois characterization, p-adically closed fields,
Koenigsmann and Prestel–Roquette. -/
theorem elementary_of_bijective_restriction
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (E M : Type) [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (h : Function.Bijective (fun σ : Gal(M/E) ↦
      AlgEquiv.restrictNormalHom (algebraicClosure k M) (σ.restrictScalars k))) :
    ∃ f : k ↪ₑ[Language.ring] E, ∀ a, f a = algebraMap k E a := by
  sorry

/-- For an extension as in Fact 2.2, every finitely generated subalgebra
admits specialization to the base field. -/
theorem exists_specialization_of_bijective_restriction
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (E M : Type) [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (h : Function.Bijective (fun σ : Gal(M/E) ↦
      AlgEquiv.restrictNormalHom (algebraicClosure k M) (σ.restrictScalars k)))
    (S : Finset E) :
    Nonempty (Algebra.adjoin k (↑S : Set E) →ₐ[k] k) := by
  obtain ⟨f, hf⟩ := elementary_of_bijective_restriction p k E M h
  exact nonempty_adjoin_algHom_of_polynomial_transfer
    (exists_polynomial_solution_of_elementary f hf) S

end SectionConjecture.Standard
