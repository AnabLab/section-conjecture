import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.Standard.FrobeniusTrace
import SectionConjecture.Standard.PureTate

/-!
# Phase 2: Bogomolov's theorem on homotheties

Proves the input `ClassicalInputs.logarithm.scalar`. See `blueprint/Phase2.md`.
-/

namespace SectionConjecture.Phase2

/-- The Lie algebra of the image
of the absolute Galois group on the rational Tate module contains the identity.
Here the Lie algebra is the linear span of logarithms of elements congruent
to the identity modulo `ℓ²`. Each logarithm exists by
`Standard.CompactRoots.existsUnique_log_limit`.

Apply both Faltings theorems over the finite extension cut out by this
congruence subgroup. A trace criterion reduces the assertion to testing
logarithms against elements of the commutant, expanded in integral endomorphisms. At
infinitely many primes the subgroup contains a Frobenius element with
pure eigenvalues. The specialization theorem for p-adic logarithms in
openai/math turns these weights into the required trace identity.

This is the arithmetic step in Bogomolov, *Points of finite order on an
abelian variety*, §2, Theorem 3, for the scalar used in Lemma 8.1
(`lem:avoid`) and Proposition 11.1 (`eq:matrix`). -/
theorem one_mem_tateLogSpan (F : Type) [Field F] [NumberField F] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime] : 1 ∈ Standard.tateLogSpan A ℓ := by
  exact Standard.one_mem_tateLogSpan_of_pure A ℓ
    (Standard.frequently_tatePure A ℓ (Standard.smallTateSubgroup A ℓ))

/-- Phase 2. Bogomolov's theorem: for an abelian
variety `A` over a number field `F` and a prime `ℓ`, the image of `Gal(K/F)` acting on the
Tate module `T_ℓ A` contains the homotheties `1 + ℓ^b` for all sufficiently large `b`.
F. A. Bogomolov, *Points of finite order on an abelian variety*, Izv. Akad. Nauk SSSR 44
(1980), §2, Theorem 3; also *Sur l'algébricité des représentations ℓ-adiques*,
C. R. Acad. Sci. Paris 290 (1980). Compactness and successive
approximation in the congruence subgroups yield the integral homotheties, including at ℓ = 2. -/
theorem bogomolov : LogBound.FixedField.Bogomolov := by
  exact Standard.bogomolov_of_mem_tateLogSpan one_mem_tateLogSpan

end SectionConjecture.Phase2
