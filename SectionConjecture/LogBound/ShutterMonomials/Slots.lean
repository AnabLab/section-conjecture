import SectionConjecture.LogBound.Coding.OutputTape
import SectionConjecture.LogBound.ArcGates.PositivePowers

/-!
# The stationary letters of a shutter monomial

Pocode 148–193. The time and the ramp are power variables.
Besides them, four constant letters contribute to a shutter
monomial. Its other point degrees are zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterMonomials

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel VolumeComparison Puiseux Arith
open Coding.OutputJets ArcGates ScalarGates
open OAI.NumberTheory.Transcendence.PolyAction (monoEval monoEval_prod)

variable {V : FI}

/-- Basis, binary base, denominator shaper and factorial in this order. -/
def fixed (V : FI) : Fin 4 → output V :=
  ![.inl (.inr ()), .inr 1, .inr 3, .inr 5]

/-- Exponents on the four constant letters. -/
def powers (a : output V →₀ ℕ) (j : Fin 4) : ℕ := a (fixed V j)

theorem split {K : Type} [CommMonoid K] (a : output V →₀ ℕ)
    (ha : ∀ i : V.α, a (.inl (.inl i)) = 0) (x : output V → K) :
    monoEval a (Function.update x (.inr 4) 1) =
      (∏ j, x (fixed V j) ^ powers (V := V) a j) *
        x (.inr 2) ^ a (.inr 2) * x (.inr 0) ^ a (.inr 0) := by
  rw [monoEval_prod]
  change (∏ i : (V.α ⊕ Unit) ⊕ Fin 6, Function.update x (.inr 4) 1 i ^ a i) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have haux (i : Fin 6) : Function.update x (.inr 4) 1 (.inr i) =
      if i = 4 then 1 else x (.inr i) := by
    by_cases h : i = 4
    · simp [h]
    · rw [Function.update_of_ne (mt Sum.inr.inj h), ite_eq_right h]
  simp [ha, Fin.prod_univ_succ, fixed, powers, haux]
  have he (b t c r d f : K) : b * (t * (c * (r * (d * f)))) = b * (c * (d * f)) * r * t := by
    ac_rfl
  exact he _ _ _ _ _ _

end
end SectionConjecture.LogBound.ShutterMonomials
