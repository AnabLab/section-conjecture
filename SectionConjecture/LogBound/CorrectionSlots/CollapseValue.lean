import SectionConjecture.LogBound.CorrectionSlots.Collapse

/-!
# Evaluation commutes with specialization

Pocode 148–193. The cutoff in the finite response only sees ramp
degree. It is unchanged by dropping any collection of other letters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open Equations.Jet JointPlan.Centres FactorialColumns MvPolynomial Finset
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {n : ℕ}

variable {A : Type} [CommRing A] [Algebra ℚ A] {S : Set (ThetaLimit n)}

/-- Keep the same values on all letters outside S. -/
def specialize (S : Set (ThetaLimit n)) (x : ThetaLimit n → A) (idx : ThetaLimit n) :=
  if idx ∈ S then 1 else x idx

omit [Algebra ℚ A] in
theorem drop_eval (m : Exponent n) (x : ThetaLimit n → A) :
    monoEval (drop S m) x = monoEval m (specialize S x) := by
  rw [monoEval_prod, monoEval_prod]
  refine prod_congr rfl fun idx _ => ?_
  by_cases hj : idx ∈ S <;> simp [drop_apply, specialize, hj]

theorem collapse_response (hu : .u ∉ S) (u : IntegerEncodingPolynomial n)
    (x : ThetaLimit n → A) (r K : ℕ) :
    response x r K (collapse S u) = response (specialize S x) r K u := by
  let f (m : Exponent n) (z : ℤ) : A := z * pulses x r K m
  change (Finsupp.mapDomain (drop S) (AddMonoidAlgebra.coeff u)).sum f = _
  rw [Finsupp.sum_mapDomain_index (by simp [f]) (by simp [f, add_mul])]
  unfold Finsupp.sum response
  exact sum_congr rfl fun m _ => by
    simp only [f, pulses, bounce, drop_eval, drop_apply, hu, ite_false]

theorem map_response {A' : Type} [CommRing A'] [Algebra ℚ A'] (φ : A →ₐ[ℚ] A')
    (u : IntegerEncodingPolynomial n) (x : ThetaLimit n → A) (r K : ℕ) :
    φ (response x r K u) = response (φ ∘ x) r K u := by
  simp only [response, pulses, bounce, monoEval_prod, map_sum, map_mul, map_intCast, map_smul,
    map_pow, map_prod, Function.comp_apply]

end
end SectionConjecture.LogBound.Coding.OutputJets
