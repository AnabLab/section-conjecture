import SectionConjecture.LogBound.ShutterMonomials.ShutterPrice
import SectionConjecture.LogBound.ArcGates.Principal
import SectionConjecture.LogBound.Coding.FactorialCost

/-!
# Integrality of the four constant letters at the selected prime

Pocode 148–193 and Proof-UniversalPrices §3. The inverse denominator
is a unit. The factorial need only be integral, even at the small
primes that divide it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterMonomials

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel VolumeComparison Puiseux Arith
open Coding.OutputJets ArcGates ScalarGates
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)

variable {V : FI}
open Encoding EncodingParameters

variable {K : Type} [Field K] [CharZero K] {p : Nat.Primes}
    {N D : ℕ} {g : EncodingParameters}

/-- The four powers prescribed by the stationary coordinates of
the marked endpoint. -/
structure Roots (N D : ℕ) (g : EncodingParameters) (β : K) (x : Fin 4 → K) : Prop where
  basis : x 0 ^ N = β
  binary : x 1 ^ N = 2
  denominator : (D : K) * x 2 ^ N = 1
  factorial : x 3 ^ N = g.H

variable {β : K} {x : Fin 4 → K} (a : Roots N D g β x)
  (hN : N ≠ 0) (σ : K →+* completedAt (some p))

include a hN in
theorem Roots.integral (hβ : ‖σ β‖ = 1) (hD : 0 < D) (hc : p.val.Coprime D) :
    ∀ i, ‖σ (x i)‖ ≤ 1 := by
  have : NeZero D := ⟨hD.ne'⟩
  intro i
  fin_cases i
  · apply (pow_le_one_iff_of_nonneg (norm_nonneg _) hN).mp
    change ‖σ (x 0)‖ ^ N ≤ 1
    rw [← norm_pow, ← map_pow, a.basis, hβ]
  · apply (pow_le_one_iff_of_nonneg (norm_nonneg _) hN).mp
    change ‖σ (x 1)‖ ^ N ≤ 1
    rw [← norm_pow, ← map_pow, a.binary, map_ofNat]
    have h := wild_nonneg (some p) 2
    rw [wild, ite_eq_right (by simp), neg_nonneg,
      Real.log_nonpos_iff (norm_nonneg _)] at h
    simpa using h
  · apply (pow_le_one_iff_of_nonneg (norm_nonneg _) hN).mp
    have he : ‖σ ((D : K) * x 2 ^ N)‖ = ‖σ 1‖ := congrArg (fun z => ‖σ z‖) a.denominator
    rw [map_mul, map_natCast, norm_mul, norm_natCast_of_wild (σ := σ)
      (LocalEstimates.Facet.wild_coprime (p.property.coprime_iff_not_dvd.mp hc)),
      one_mul, map_pow, norm_pow, map_one, norm_one] at he
    exact he.le
  · exact Coding.factorial_integral a.factorial hN σ

end
end SectionConjecture.LogBound.ShutterMonomials
