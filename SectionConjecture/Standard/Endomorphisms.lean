import SectionConjecture.Inputs.LogBound.Tate

/-!
# Endomorphisms of an abelian variety act faithfully on its Tate modules

The main theorem still takes `LogBound.FixedField.IntegralEndomorphisms` as a hypothesis
(`ClassicalInputs.logarithm.integral`). openai/math proves what is needed to derive it. Once
the theorem below is proved, the hypothesis is removed.
-/

namespace SectionConjecture.Standard

/-- In characteristic zero, the endomorphisms of an abelian variety form a finitely generated
group, and they act faithfully on each Tate module (Milne, *Abelian Varieties*, v1.1,
Theorem 9.14, without the statement on cokernels). Used for Proposition 11.1
(`prop:kummer2`).

A possible route through openai/math, in `OAI/NumberTheory/Transcendence/MixedTate/AV/`:

* Over a field embedded in `ℂ`, an endomorphism is determined by its action on the Lie algebra
  (`Good.dEnd_injective` in `Exp.lean`).
* This action preserves the period lattice (`d_mem_lattice` in `Lattice.lean`), which is a
  lattice of finite rank (`isZLattice`, `finrank_lattice`). So the endomorphisms embed in the
  endomorphisms of a finitely generated free group.
* An endomorphism that kills all `ℓ`-power torsion maps the lattice into `⋂ ℓⁿ Λ = 0`. See also
  `hom_ext_torsion` in `HomDesc.lean`.
* `SectionConjecture.AbelianVarieties` has the passage between `SAV.AbVar` and the group
  schemes of openai/math.

The statement allows fields too large to embed in `ℂ`. For these, descend to a finitely
generated field, or say on the issue that you need a weaker statement: the project uses only
`K = ℂ_[p]`. -/
theorem integralEndomorphisms : LogBound.FixedField.IntegralEndomorphisms := by
  sorry

end SectionConjecture.Standard
