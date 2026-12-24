import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.PrimeCounting
import SectionConjecture.Standard.SplitCompletelyPadic
import SectionConjecture.Standard.SplitDensityCount

/-!
# Chebotarev's theorem for completely split primes

The choice of `p` in §5 of the draft (`splitglobal.tex` l.29–32) uses Chebotarev's density
theorem for the primes splitting completely in a finite Galois extension `M/ℚ`. A prime `p`
splits completely in `M` exactly when every embedding `M → ℂ_p` lands in `ℚ_p`, that is, when
every completion of `M` above `p` is `ℚ_p`; this is the form used by `IsGoodPrime`.
-/

open Filter Topology IsDedekindDomain Rat.HeightOneSpectrum
open scoped NumberField

namespace SectionConjecture.Standard

/-- **Chebotarev's density theorem, for the identity class.** For a finite Galois extension
`M/ℚ`, the primes `p` splitting completely in `M`, i.e. such that every embedding `M → ℂ_p` lands
in `ℚ_p`, have natural density `1 / [M : ℚ]`.
J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Benjamin, 1968, Chapter I,
§2.2 (natural density form); J. Neukirch, *Algebraic Number Theory*, Springer, 1999,
Chapter VII, Theorem 13.4 (Dirichlet density form).

This is TauCeti's ideal-theoretic form,
`NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet_one`
(`TauCeti/NumberTheory/Chebotarev/PrimeCounting/SplitsCompletely.lean`), for `K = ℚ`: the prime
count over `HeightOneSpectrum (𝓞 ℚ)` is a count of rational primes (`primeCount_rat_eq_ncard`,
`primeCount_rat_univ`), and complete splitting is the embedding condition
(`ncard_primesOver_eq_finrank_iff`). -/
theorem tendsto_ncard_splitCompletely_div_primeCounting (M : Type) [Field M] [NumberField M]
    [IsGalois ℚ M] :
    Tendsto (fun N : ℕ ↦
      ({p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, haveI := Fact.mk hp;
          ∀ τ : M →+* ℂ_[p], Set.range τ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])}.ncard : ℝ) /
        Nat.primeCounting N) atTop (𝓝 (1 / Module.finrank ℚ M)) := by
  have hS : {v : HeightOneSpectrum (𝓞 ℚ) |
      (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank ℚ M} =
      {v | haveI := Fact.mk (prime_natGenerator v);
        ∀ τ : M →+* ℂ_[natGenerator v],
          Set.range τ ⊆ Set.range (algebraMap ℚ_[natGenerator v] ℂ_[natGenerator v])} := by
    ext v
    have := Fact.mk (prime_natGenerator v)
    exact ncard_primesOver_eq_finrank_iff v rfl
  have h := NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet_one ℚ M
  rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank, hS,
    NumberField.Set.hasNaturalDensity_def] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  rw [Function.comp_apply, primeCount_rat_univ,
    primeCount_rat_eq_ncard (fun p hp ↦ haveI := Fact.mk hp;
      ∀ τ : M →+* ℂ_[p], Set.range τ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])) N]

end SectionConjecture.Standard
