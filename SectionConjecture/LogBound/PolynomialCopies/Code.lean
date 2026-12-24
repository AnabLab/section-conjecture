import SectionConjecture.LogBound.PolynomialCopies.Operations

/-!
# The monomial list on one shape

Sections 16 and 18 (`sec:merge`, `sec:code4`). An operation
on each of the original inputs, with the selected output unchanged.
The monomial list of the larger model has exactly the old support.
-/

namespace SectionConjecture.LogBound.PolynomialCopies

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

variable (p : s.O → s.S → MonomialWeights s.Q) (w : s.O → I → MonomialWeights s.Q)

/-- Leave the scalar operations in their places. Assign the operation
on polynomial i to the single first derivative in its new variable. -/
def code : (model s h y I).Code :=
  fun o => Sum.elim (p o) (Function.extend (axis s.d) (w o) 0)

/-- Read a scalar operation. -/
theorem scalar (o : s.O) (j : s.S) :
    code s h y p w o (.inl j) = p o j := rfl

/-- Read an operation on one polynomial block. -/
theorem polynomial (o : s.O) (i : I) :
    code s h y p w o (.inr (axis s.d i)) = w o i :=
  (distinct s.d).extend_apply _ _ _

/-- All other derivatives are inactive. -/
theorem inactive (o : s.O) (j : (model s h y I).Pin)
    (hj : ¬∃ i : I, axis s.d i = j) :
    code s h y p w o (.inr j) = 0 :=
  Function.extend_apply' (f := axis (Y := s.Y) s.d) (w o) 0 j hj

/-- The encoding creates no new monomials and deletes none, even if
the same monomial occurs in several blocks. -/
theorem support (a : s.Q →₀ ℕ) :
    a ∈ (model s h y I).support (code s h y p w) ↔
      (∃ o j, a ∈ (p o j).support) ∨ ∃ o i, a ∈ (w o i).support := by
  rw [Shape.mem_support]
  constructor
  · rintro ⟨o, j | j, hj⟩
    · exact Or.inl ⟨o, j, hj⟩
    · by_cases h' : ∃ i : I, axis s.d i = j
      · obtain ⟨i, rfl⟩ := h'
        rw [polynomial] at hj
        exact Or.inr ⟨o, i, hj⟩
      · rw [inactive s h y p w o j h', support_zero] at hj
        exact (Finset.notMem_empty _ hj).elim
  · rintro (⟨o, j, hj⟩ | ⟨o, i, hi⟩)
    · exact ⟨o, .inl j, hj⟩
    · refine ⟨o, .inr (axis s.d i), ?_⟩
      rwa [polynomial]

end
end SectionConjecture.LogBound.PolynomialCopies
