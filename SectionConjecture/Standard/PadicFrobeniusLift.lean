import Mathlib.NumberTheory.Padics.Complex

/-!
# Frobenius lifts in `Aut(ℂ_p)`

For a finite extension `K₀` of `ℚ_p` inside `ℂ_p` with residue field `𝔽_q`, there is a continuous
automorphism of `ℂ_p` over `K₀` that acts on the residue field `𝔽̄_p` of `O_{ℂ_p}` as `x ↦ x^q`.
It is used for Lemma 4.2 (`lem:splitcount`, draft §4, `splitlocal.tex` l.294–300): the Frobenius
of the residual abelian variety acts on `U = T_p 𝒜₀(𝔽̄_p)` through such an automorphism.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Let `K₀ ⊆ ℂ_p` be a finite extension of `ℚ_p`. There are an automorphism
`σ` of `ℂ_p` over `K₀`, isometric for the norm of `ℂ_p`, and an integer `q ≥ 2` (the cardinality
of the residue field of `K₀`) such that `σ x ≡ x^q` modulo the maximal ideal of `O_{ℂ_p}` for all
`x ∈ O_{ℂ_p}`.

Take an element of `Gal(K̄₀/K₀)` restricting to the arithmetic Frobenius of the maximal unramified
extension of `K₀` (J.-P. Serre, *Local Fields*, Springer 1979, Ch. III, §5; J. Neukirch,
*Algebraic Number Theory*, Springer 1999, Ch. II, §9). It is an isometry of `K̄₀`, because the
absolute value of `K₀` extends uniquely to `K̄₀` (Neukirch, Ch. II, Theorem 4.8), so it extends by
continuity to the completion `ℂ_p` of `K̄₀`. It raises every root `ω` of `X^{q^f} − X` to `ω^q`,
and every element of `O_{ℂ_p}` is congruent to such a Teichmüller representative modulo the
maximal ideal, since the residue field of `O_{ℂ_p}` is an algebraic closure of `𝔽_p`.

Searched Mathlib, TauCeti, openai/math and this project. TauCeti has arithmetic Frobenius lifts
(`TauCeti.exists_isArithFrobeniusLift`, `TauCeti.isArithFrobeniusLift_iff`) for the algebraic
closure of a nonarchimedean local field in its `ValuativeRel` framework, and Mathlib has the
invariance of the spectral norm under automorphisms (`spectralNorm_eq_of_equiv`) and the
completion `ℂ_p` of `PadicAlgCl p`. No dependency has automorphisms of `ℂ_p`. -/
theorem exists_padicComplex_frobeniusLift (p : ℕ) [Fact p.Prime]
    (K₀ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K₀] :
    ∃ σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧ (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1 := by
  sorry

end SectionConjecture.Standard
