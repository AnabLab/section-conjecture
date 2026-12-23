import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.Standard.EtaleSemisimplicity
import SectionConjecture.Standard.TateCohomology

/-!
# Faltings' theorems on Tate modules over number fields

The main theorem still takes both theorems as hypotheses (`ClassicalInputs.logarithm.semisimple`
and `ClassicalInputs.logarithm.commutant`). The semisimplicity proof uses the degree-one case of
`OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim.Theorem.assembled` in
`OAI/NumberTheory/Transcendence/Proofs/PeriodComparison.lean`, with the statement in
`MumfordTate/Spec/Claim.lean`. Once a theorem below is proved, its hypothesis is removed.
-/

namespace SectionConjecture.Standard

/-- Faltings: over a number field, the rational Tate module of an abelian variety is a
semisimple Galois representation (Milne, *Abelian Varieties*, v1.1, Theorem 19.2). Used for
(11.4) (`eq:matrix`).

Apply the assembled Mumford–Tate theorem to degree one. The dual Tate module embeds
equivariantly in étale cohomology. Pull invariant complements back, pass to any
algebraically closed overfield, then use annihilators to return to the original action. -/
theorem faltings_semisimplicity : LogBound.FixedField.FaltingsSemisimplicity := by
  intro F K _ _ _ _ _ A ℓ hℓ
  obtain ⟨r, hr⟩ := AV.tate_card A K ℓ
  have := TauCeti.TateModule.finite_of_natCard hr
  apply isSemisimpleModule_adjoin_of_dual_invariant_complements
    (fun σ : Gal(K/F) ↦ LogBound.FixedField.linear A K ℓ (A.map σ.toAlgHom))
  apply LogBound.FixedField.stable_dual_complements_of_algebraicClosure A ℓ
  exact dual_tate_invariant_complements (L := algebraicClosure F K)
    (@exists_semisimple_geometric_pullET) A ℓ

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
