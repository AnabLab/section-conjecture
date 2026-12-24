import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The Eisenstein expansion at bounded different (draft Lemma 2.4)

Lemma 2.4 of the draft (`lem:eisen`, intnorms.tex l.313–330), item B3 of the Theorem 5.1 work
list (#557). Setup (l.315–319): for a finite extension `L/k` of a finite unramified extension
`k/ℚ_p`, let `L₀` be the maximal unramified subextension, `R = O_{L₀}`, `e = [L : L₀]`, and `ϖ` a
uniformizer of `L` with Eisenstein polynomial `P` over `R`, so that `v_p(P'(ϖ)) = ∂(L/k)`.
"Everything below allows `e` and `[L₀ : k]` to vary."

We work inside `ℂ_p`, with `‖p‖ = p⁻¹`. A finite extension `L₀` of `ℚ_p` is unramified when its
nonzero elements have norms in `p^ℤ`; then `R` is the set of elements of `L₀` of norm `≤ 1` and
`pR` the set of those of norm `< 1`. A monic `P` with coefficients in `R`, non-leading
coefficients in `pR` and constant term of norm `p⁻¹` is Eisenstein, any root `ϖ` is a uniformizer
of `L = L₀(ϖ)`, and every pair `(L, ϖ)` as in the draft arises this way. Since `L₀/k` is
unramified, `∂(L/k) = v_p(P'(ϖ))`. The threshold for `n` depends on `p, H, a, N` only, so we may
take `k = ℚ_p`. A power series `G = ∑ cᵢ tⁱ ∈ R[[t]]` lies in `(p^a, t^{Ne})` when `‖cᵢ‖ ≤ p^{-a}`
for `i < Ne`.
-/

namespace SectionConjecture.PartI

open Polynomial

/-- **The Eisenstein expansion at bounded different** (draft Lemma 2.4, `lem:eisen`,
intnorms.tex l.321–330). Suppose `∂(L/k) ≤ H` and `G ∈ R[[t]]` satisfies `G(ϖ) = 0` and
`G' ∈ p^n R[[t]]`. For any fixed `a, N` and all `n` large enough in terms of `p, H, a, N`,
`G ∈ (p^a, t^{Ne}) R[[t]]`. -/
theorem eisenstein_expansion (p : ℕ) [Fact p.Prime] (H : ℝ) (a N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L₀ : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] L₀ →
      (∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) →
      ∀ (P : ℂ_[p][X]) (ϖ : ℂ_[p]), P.Monic → 1 ≤ P.natDegree → (∀ i, P.coeff i ∈ L₀) →
        (∀ i < P.natDegree, ‖P.coeff i‖ < 1) → ‖P.coeff 0‖ = (p : ℝ)⁻¹ →
        P.eval ϖ = 0 → (p : ℝ) ^ (-H) ≤ ‖P.derivative.eval ϖ‖ →
      ∀ c : ℕ → ℂ_[p], (∀ i, c i ∈ L₀ ∧ ‖c i‖ ≤ 1) →
        HasSum (fun i ↦ c i * ϖ ^ i) 0 →
        (∀ i : ℕ, ‖((i + 1 : ℕ) : ℂ_[p]) * c (i + 1)‖ ≤ (p : ℝ) ^ (-(n : ℤ))) →
        ∀ i < N * P.natDegree, ‖c i‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  sorry

end SectionConjecture.PartI
