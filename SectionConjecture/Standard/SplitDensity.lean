import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.PrimeCounting

/-!
# Chebotarev's theorem for completely split primes

The choice of `p` in §5 of the draft (`splitglobal.tex` l.29–32) uses Chebotarev's density
theorem for the primes splitting completely in a finite Galois extension `M/ℚ`. A prime `p`
splits completely in `M` exactly when every embedding `M → ℂ_p` lands in `ℚ_p`, that is, when
every completion of `M` above `p` is `ℚ_p`; this is the form used by `IsGoodPrime`.
-/

open Filter Topology

namespace SectionConjecture.Standard

/-- **Standard result.** (Chebotarev's density theorem, for the identity class.) For a finite
Galois extension `M/ℚ`, the primes `p` splitting completely in `M`, i.e. such that every
embedding `M → ℂ_p` lands in `ℚ_p`, have natural density `1 / [M : ℚ]`.
J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Benjamin, 1968, Chapter I,
§2.2 (natural density form); J. Neukirch, *Algebraic Number Theory*, Springer, 1999,
Chapter VII, Theorem 13.4 (Dirichlet density form).

TauCeti proves the ideal-theoretic form,
`NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet_one`
(`TauCeti/NumberTheory/Chebotarev/PrimeCounting/SplitsCompletely.lean`), but two modules it
imports do not compile against the pinned Mathlib and are not covered by
`scripts/TauCeti-compat.patch`: `NumberField/PrimeIdeal.lean` (l.98) and
`NumberField/TotallyPositive.lean` (l.140, l.176, `MonoidHom.coe_ofClass`). This follows from it for
`K = ℚ`, once the prime count over `HeightOneSpectrum (𝓞 ℚ)` is matched with `Nat.primeCounting`
and complete splitting (`frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank`) with the
embedding condition. -/
theorem tendsto_ncard_splitCompletely_div_primeCounting (M : Type) [Field M] [NumberField M]
    [IsGalois ℚ M] :
    Tendsto (fun N : ℕ ↦
      ({p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, haveI := Fact.mk hp;
          ∀ τ : M →+* ℂ_[p], Set.range τ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])}.ncard : ℝ) /
        Nat.primeCounting N) atTop (𝓝 (1 / Module.finrank ℚ M)) := by
  sorry

end SectionConjecture.Standard
