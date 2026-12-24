import SectionConjecture.Standard.KummerDefect

/-!
# Saturation of the integral Kummer image

For an abelian variety `A` over a number field `K` and an embedding `σ : K → ℂ_p` with completion
`K_σ = localField p σ`, the `ℤ_p`-span of the Kummer image of `A(K_σ)` in `H¹(K_σ, T_pA)` is
saturated: the quotient is torsion-free (`isTorsionFree_kummerImage`). This is the first step of
the proof of Lemma 5.3 (draft §5, `lem:kcost`, `splitglobal.tex` l.478–480).
-/

open TauCeti SAV

namespace SectionConjecture.Standard

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- **Standard result.** The integral Kummer image is saturated. For an abelian variety `A` over a
number field `K` and an embedding `σ : K → ℂ_p`, with completion `K_σ` (`localField p σ`), the
quotient of `H¹(K_σ, T_pA)` by the `ℤ_p`-span of the Kummer image `κ(A(K_σ))` is torsion-free.

Draft §5, proof of Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.478–480): "The integral Kummer image
is saturated, since its quotient in `H¹(K_v, T_pJ_n)` embeds in `T_pH¹(K_v, J_n)` by the Kummer
sequences and is torsion-free." In detail:
* The Kummer sequences `0 → A(K_σ)/p^n → H¹(K_σ, A[p^n]) → H¹(K_σ, A)[p^n] → 0` pass to the
  limit, since all terms are finite.
* `H¹(K_σ, T_pA) = lim H¹(K_σ, A[p^n])` for continuous cochains (J. Tate, *Relations between K₂
  and Galois cohomology*, Invent. Math. 36 (1976), Prop. 2.2).
* Together these give `0 → A(K_σ)^∧_p → H¹(K_σ, T_pA) → T_pH¹(K_σ, A) → 0`.
* A Tate module is torsion-free.
* The image of `A(K_σ)^∧_p` is the `ℤ_p`-span of `κ(A(K_σ))`, since `A(K_σ)` is a compact
  `p`-adic Lie group. -/
theorem isTorsionFree_kummerImage (A : AbVar K) (σ : K →+* ℂ_[p]) :
    Module.IsTorsionFree ℤ_[p] (continuousCohomology 1 (tateRep A (localField p σ) p) ⧸
      kummerImage A (localField p σ) p) := by
  sorry

end SectionConjecture.Standard
