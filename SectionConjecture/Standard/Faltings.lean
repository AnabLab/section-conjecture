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
(`eq:matrix`). This needs further decomposition.

A possible route: an endomorphism that commutes with Galois commutes with the Zariski closure
of its image, hence with the Mumford–Tate group (`Claim.Theorem.assembled`, as in
`faltings_semisimplicity`). So it is a linear combination of endomorphisms of the Hodge
structure. These come from endomorphisms of the abelian variety over an algebraic closure, by
Riemann's theorem (`hom_of_ratLie` in
`OAI/NumberTheory/Transcendence/MixedTate/AV/HomDesc.lean`). Averaging over a finite Galois
group gives endomorphisms over the number field. This route needs the comparison of the
rational Tate module with étale cohomology as an isomorphism, not only as an embedding.

The project uses only `ℓ = 2` and `K = ℂ_[p]`. -/
theorem faltings_commutant : LogBound.FixedField.FaltingsCommutant := by
  sorry

end SectionConjecture.Standard
