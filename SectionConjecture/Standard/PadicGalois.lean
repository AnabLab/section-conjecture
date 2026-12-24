import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Standard.PadicallyClosed

/-!
# Absolute Galois characterization of p-adically closed fields
-/

namespace SectionConjecture.Standard

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Standard result.** The Galois characterization of p-adically closed fields: a field whose
absolute Galois group is topologically isomorphic to that of a finite extension of `ℚ_p` is
p-adically closed. J. Koenigsmann, *From p-rigid elements to valuations (with a
Galois-characterization of p-adic fields)*, J. reine angew. Math. 465 (1995), 165–182,
Thm. 4.1 (`G_K` isomorphic to an open subgroup of `G_{ℚ_p}`); I. Efrat, *A Galois-theoretic
characterization of p-adically closed fields*, Israel J. Math. 91 (1995), 273–284, Thm. A for
`p ≠ 2`. This is J. Koenigsmann, arXiv:math/0305226v1, Fact 2.1 (4) ⇒ (1), p. 8.

Searched Mathlib, openai/math and the other pinned dependencies for Koenigsmann, Efrat, Pop and
the Galois characterization of p-adically closed fields. This needs further decomposition. -/
theorem exists_isPadicallyClosed_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ (d : ℕ) (V : ValuationSubring E), IsPadicallyClosed p d V := by
  sorry

/-- **Standard result.** J. Koenigsmann, *On the ‘section conjecture’ in anabelian
geometry*, arXiv:math/0305226v1, Fact 2.1 (4) ⇒ (3), p. 8. If the absolute
Galois group of a characteristic-zero field is topologically isomorphic to that of
a finite extension of ℚₚ, its ring theory is the theory of some finite extension
of ℚₚ. The two finite extensions need not be identified by this step.

Searched Mathlib, openai/math and the other pinned dependencies for Koenigsmann,
the Galois characterization of p-adically closed fields and p-adic closures.
This needs further decomposition. -/
theorem exists_padic_model_of_galois_equiv
    (p : ℕ) [Fact p.Prime] (k N : Type) [Field k] [Field N] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k N] [IsAlgClosed N] [Algebra.IsAlgebraic k N]
    (E M : Type) [Field E] [CharZero E] [Field M] [Algebra E M]
    [IsAlgClosed M] [Algebra.IsAlgebraic E M]
    (e : Gal(M/E) ≃* Gal(N/k)) (he : Continuous e) (he' : Continuous e.symm) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[p] L),
      FiniteDimensional ℚ_[p] L ∧ (E ≅[Language.ring] L) := by
  obtain ⟨d, V, hV⟩ := exists_isPadicallyClosed_of_galois_equiv p k N E M e he he'
  obtain ⟨L, _, _, hL, -, hEL⟩ := exists_padic_model_of_isPadicallyClosed p hV
  exact ⟨L, _, _, hL, hEL⟩

end SectionConjecture.Standard
