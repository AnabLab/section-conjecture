import SectionConjecture.Standard.LocalTateH1Finite

/-!
# The rank of `H¹(G_L, T_pA)` over a finite extension of `ℚ_p`

For an abelian variety `A` of dimension `g` and a finite extension `L` of `ℚ_p`,
`H¹(G_L, T_pA)` has rank `2g [L : ℚ_p]` over `ℤ_p` (`finrank_tateRep_H1_eq`). This is Tate's
local Euler characteristic formula for `V_pA`, whose `H⁰` and `H²` vanish.
-/

open TauCeti SAV Module

namespace SectionConjecture.Standard

noncomputable section

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type)
  [Field L] [Algebra k L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- **Standard result.** `H¹(G_L, T_pA)` has rank `2g [L : ℚ_p]` over `ℤ_p`, for `L` finite over
`ℚ_p` and `g = dim A`. This is Tate's local Euler characteristic formula
`dim H⁰ - dim H¹ + dim H² = -[L : ℚ_p] dim V` for `V = V_pA`, of dimension `2g`, whose `H⁰` and
`H²` vanish (`subsingleton_tateRep_H0`, `exists_nsmul_eq_zero_tateRep_H2`); it follows from the
formula for the finite modules `A[p^n]` (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed.,
I.2.8; J.-P. Serre, *Galois Cohomology*, II.5.7, Theorem 5) by passing to the limit over `n`
(J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2). In Lean:
`#H¹(A[p^n]) = #H⁰(A[p^n]) · #H²(A[p^n]) · p^{2gn [L : ℚ_p]}` by
`card_continuousCohomology_one_padic`, with bounded `H⁰` and `H²` (`TateLevels.exists_card_H0_le`,
`TateLevels.exists_card_H2_le`); the sequence `0 → T_pA → T_pA → A[p^n] → 0` gives
`H¹(T_pA)/p^n ↪ H¹(A[p^n])` with cokernel in `H²(G_L, T_pA)`, which is finite, being a limit of
the bounded `H²(A[p^n])`. Searched Mathlib, TauCeti and openai/math: none has the Euler
characteristic formula for `ℓ`-adic coefficients; the project has it for finite modules only. -/
theorem finrank_tateRep_H1_eq :
    finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p)) = 2 * A.dimNat * finrank ℚ_[p] L := by
  sorry

end

end SectionConjecture.Standard
