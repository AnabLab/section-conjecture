import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-! # Cyclic cyclotomic splitting of Brauer classes over number fields -/

open TauCeti.ClassFieldTheory

namespace SectionConjecture.Standard

/-- **Standard result.** Every Brauer class over a number field splits over a
cyclic cyclotomic extension. Equivalently, the class comes by inflation from that
extension. Here cyclotomic means embeddable in a field obtained by adjoining roots
of unity.

J. S. Milne, *Class Field Theory*, ch. VII, Proposition 7.2, pp. 220–221. Searched
Mathlib, openai/math, TauCeti and ClassFieldTheory. TauCeti's `exists_relBrInfl_eq`
gives a finite normal splitting extension, without the cyclic cyclotomic conclusion.
Kronecker–Weber alone requires an abelian extension to start with. This needs further
decomposition. -/
theorem exists_cyclic_cyclotomic_splitting (K : Type) [Field K] [NumberField K] (x : Br K) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), IsCyclic (E ≃ₐ[K] E) ∧
      (∃ (N : ℕ) (_ : NeZero N), Nonempty (E →ₐ[K] CyclotomicField N K)) ∧
      x ∈ (relBrInfl K E E.val).range := by
  sorry

end SectionConjecture.Standard
