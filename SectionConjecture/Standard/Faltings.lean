import SectionConjecture.Standard.GeometricCommutant
import SectionConjecture.Inputs.LogBound.Tate

/-!
# Faltings' theorems on Tate modules over number fields

The main theorem still takes both theorems as hypotheses (`ClassicalInputs.logarithm.semisimple`
and `ClassicalInputs.logarithm.commutant`). openai/math has no statement about Tate modules over
number fields, but it proves the Mumford–Tate conjecture in a form from which both should follow:
`OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim.Theorem.assembled` in
`OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean`, with the statement in
`MumfordTate/Spec/Claim.lean`. Once a theorem below is proved, its hypothesis is removed.
-/

namespace SectionConjecture.Standard

/-- Faltings: over a number field, the rational Tate module of an abelian variety is a
semisimple Galois representation (Milne, *Abelian Varieties*, v1.1, Theorem 19.2). Used for
(11.4) (`eq:matrix`).

A possible route: `Claim.Theorem.assembled` says that the Galois representation on the étale
cohomology of a smooth projective variety over a finitely generated field of characteristic zero
is semisimple (`Conclusions` and `Success` in `MumfordTate/Spec/Claim.lean`). Apply it to the
abelian variety in degree one. The dual of the rational Tate module embeds in this cohomology
by `rational` and `rational_inj` in
`OAI/AlgebraicGeometry/FunctionFieldBSD/FrobeniusPolynomials/Kummer.lean`. The embedding has to
commute with Galois. `rational_pull` shows this only for homomorphisms over the algebraically
closed field, but `cl_pull` in `Deck.lean`, on which it rests, allows more general maps.
Subrepresentations and duals of semisimple representations are semisimple.

The project uses only `ℓ = 2` and `K = ℂ_[p]`. -/
theorem faltings_semisimplicity : LogBound.FixedField.FaltingsSemisimplicity := by
  sorry

/-- Faltings: over a number field, an endomorphism of the rational Tate module of an abelian
variety that commutes with Galois is a linear combination of endomorphisms of the abelian
variety (Milne, *Abelian Varieties*, v1.1, Theorem 19.3, for `A = B`). Used for (11.4)
(`eq:matrix`).

Commutation extends to algebraic monodromy. Given an expansion in geometric
endomorphisms, average over the finite action on the terms and descend the invariant
sums to the number field. The geometric comparison remains in
`exists_geometric_expansion_of_monodromy`. -/
theorem faltings_commutant : LogBound.FixedField.FaltingsCommutant := by
  intro F K _ _ _ _ _ A ℓ _ X hX
  exact commutant_of_geometric_expansion A ℓ X hX

end SectionConjecture.Standard
