import SectionConjecture.LogBound.Coding.OutputTape
import SectionConjecture.LogBound.Coding.SharedCode

/-!
# Prices of the physical tape

Proof-Bands §3 and pocode 148–193. Every exponent in the actual
tape pays the same price as an exponent from the finite encoder.
The shared tape is independent of the denominator and shutter.
Only strictly positive shutter degrees occur on the two changes.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Filter Real Scales PriceBounds Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Components Polynomials GroundRows
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {F K : Type} [Field F] [NumberField F] [Field K]
  {V : FI} {θ : F} {p : Nat.Primes} {R r : ℕ} {ι : F →+* K}
  {q : Pair V p θ R} {b : Polynomials V q.β R}
  {B : Band} {k c : ℝ} {u : IntegerEncodingPolynomial (arity V)}

/-- A positive ramp degree and the per-ramp budgets of the physical letters.
For the shared code the denominator and shutter allowances are both zero. -/
def Priced (B : Band) (k : ℝ) (R : ℕ) (binary point : ℝ) (den shutter : ℕ)
    (w : MvPolynomial (output V) ℤ) : Prop :=
  ‖w‖ ≤ k ^ (5 + code.feeDegree (arity V) R) ∧
    ∀ m ∈ w.support,
      let l := m (.inr 2)
      0 < l ∧ l ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
      (m (.inr 1) : ℝ) ≤ binary * l ∧ m (.inr 5) ≤ R * l ∧
      m (.inr 3) ≤ den * l ∧ m (.inr 4) ≤ shutter * l ∧
      (m (.inr 0) : ℝ) ≤ point * l ∧ ∀ i, (m (.inl i) : ℝ) ≤ point * l

/-- The shared monomials in the physical slots. -/
theorem shared_price {P : MvPolynomial V.α K} (h : Encodes ι q b B k r P u) :
    Priced B k R (ordinary B k) (k ^ B.τ₁) 0 0 (tape V u) := by
  refine ⟨(tape_bound u).trans h.1, fun a ha => ?_⟩
  obtain ⟨m, hm, rfl⟩ := tape_support u ha
  obtain ⟨hl, hk, hc, hw, hb, hj, ht, hx⟩ := h.2.1 m hm
  refine ⟨hl, hk, hb, hj, ?_, ?_, ht, fun i => hx (.inl (Fintype.equivFin _ i))⟩
  · rw [zero_mul]
    exact hc.le
  · rw [zero_mul]
    exact hw.le

/-- Support of both changes after collecting coefficients on the tape. -/
theorem extra_price {D a : ℕ} {U : MvPolynomial (Key (arity V)) ℚ} {f : Payload V}
    (h : Transmits B k c D a r R U f u) :
    Priced B k R (code.binaryFactor R c * ramp B k) (c * ramp B k)
      (R + 1) (switchAt U (switchPoly R)).totalDegree (tape V u) ∧
      ∀ m ∈ (tape V u).support, 0 < m (.inr 4) := by
  constructor
  · refine ⟨(tape_bound u).trans h.1, fun a ha => ?_⟩
    obtain ⟨m, hm, rfl⟩ := tape_support u ha
    obtain ⟨hl, hk, _, _, hb, hc, hj, hw, ht, hx⟩ := h.2.1 m hm
    exact ⟨hl, hk, hb, hj, hc, hw, ht, fun i => hx (.inl (Fintype.equivFin _ i))⟩
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := tape_support u ha
    exact (h.2.1 m hm).2.2.1

end
end SectionConjecture.LogBound.Coding.OutputJets
