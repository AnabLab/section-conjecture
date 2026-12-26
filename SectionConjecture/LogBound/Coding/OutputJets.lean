import SectionConjecture.LogBound.Coding.RampUnit
import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

/-!
# The output slots of the finite identity

Pocode 135–176 and 365–373. Allocate the point and basis variables
to one half of the finite encoder's input slots, and specialize the
unused half and the dummy selector to one. Take ordinary jets in the
point, basis, time, digit, ramp, denominator, shutter and factorial
variables. The three required flatness conditions then follow at every
order at most R.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters

variable (V : FI)

/-- The point and basis inputs, prior to adding time. -/
abbrev arity : ℕ := Fintype.card (withBasis V).α

abbrev output := (outputSpace V).α

/-- Embed an ordinary input polynomial into the key type of the encoder. -/
def key : Option (withBasis V).α ↪ Key (arity V) where
  toFun := Option.map (fun i => .inl (Fintype.equivFin (withBasis V).α i))
  inj' := by
    rintro (_|i) (_|j) <;> simp

/-- Include the ordinary input variables and time in the full output. -/
def position : Option (withBasis V).α → output V
  | none => .inr 0
  | some i => .inl i

variable {V} (d : ℕ) (z : output V → ℂ)

/-- Evaluate a digit letter on the displaced output variables.
The two constant cases need no logarithm or jet coordinate. -/
def letter : ThetaLimit (arity V) → Ambient.Space ℂ (output V) d
  | .t => Ambient.coord d z (.inr 0)
  | .b => Ambient.coord d z (.inr 1)
  | .u => Ambient.coord d z (.inr 2)
  | .c => Ambient.coord d z (.inr 3)
  | .w => Ambient.coord d z (.inr 4)
  | .j => Ambient.coord d z (.inr 5)
  | .v => 1
  | .x (.inl i) => Ambient.coord d z (.inl ((Fintype.equivFin (withBasis V).α).symm i))
  | .x (.inr _) => 1

theorem letter_key (i : Option (withBasis V).α) :
    letter d z (port (key V i)) = Ambient.coord d z (position V i) := by
  cases i with
  | none => rfl
  | some i =>
    change Ambient.coord d z (.inl ((Fintype.equivFin (withBasis V).α).symm
      (Fintype.equivFin (withBasis V).α i))) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The renamed rational payload has its original value, including
all mixed derivatives in the ambient point and time variables. -/
theorem payload (f : MvPolynomial (Option (withBasis V).α) ℚ) :
    aeval (letter d z ∘ port) (rename (key V) f) =
      aeval (Ambient.coord d z ∘ position V) f := by
  rw [aeval_rename, show (letter d z ∘ port) ∘ key V = Ambient.coord d z ∘ position V from
    funext (letter_key d z)]

variable {R : ℕ}

theorem nil (hd : d ≤ R) (i : output V) : Ambient.delta ℂ (output V) d i ^ R = 0 :=
  pow_eq_zero_of_le hd (JetUnit.nil i)

/-- The binary, factorial and denominator variables are independent
ordinary displacements, with exact central values. -/
theorem flat (hd : d ≤ R) {J D : ℕ} (hb : z (.inr 1) = 2) (hj : z (.inr 5) = J)
    (hc : D * z (.inr 3) = 1) :
    (2 - letter d z .b) ^ R = 0 ∧ (letter d z .j - J) ^ R = 0 ∧
    (1 - D * letter d z .c) ^ R = 0 := by
  have h : (D : Ambient.Space ℂ (output V) d) *
      algebraMap ℂ (Ambient.Space ℂ (output V) d) (z (.inr 3)) = 1 := by
    simpa using congrArg (algebraMap ℂ (Ambient.Space ℂ (output V) d)) hc
  simp only [letter, Ambient.coord, hb, hj, map_natCast, map_ofNat, mul_add, h,
    add_sub_cancel_right, sub_add_cancel_right]
  have hn (x : Ambient.Space ℂ (output V) d) (hx : x ^ R = 0) : (-x) ^ R = 0 := by
    rw [show -x = (-1) * x by ring, mul_pow, hx, mul_zero]
  exact ⟨hn _ (nil d hd _), nil d hd _, hn _ (by rw [mul_pow, nil d hd, mul_zero])⟩

end
end SectionConjecture.LogBound.Coding.OutputJets
