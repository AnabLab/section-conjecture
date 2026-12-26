import SectionConjecture.LogBound.PhysicalRatios.Ratios

/-!
# The three lists of the finite encoder

Pocode 85–193. Use the support hypotheses of the physical
transmissions. Both moving operations have the same bound except
for the degree of the fixed switch polynomial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PhysicalRatios

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Scales PriceBounds MvPolynomial Coding Coding.OutputJets Components SmallColumns
open scoped Classical

variable {V : FI} {K F : Type} [Field K] [Field F] [NumberField F]
  {θ : F} {p : Nat.Primes} {R D a : ℕ} {ι : F →+* K}
  {q : Pair V p θ R} {b : Polynomials V q.β R}
  {B : Band} {k c : ℝ} {u : IntegerEncodingPolynomial (arity V)}

theorem shared {P : MvPolynomial (Option V.α) K}
    (h : Shared ι q b B k R P u) (m) (hm : m ∈ u.support) :
    Within B k (common V B k R) m := by
  obtain ⟨hu, hK, hc, hw, hb, hj, ht, hx⟩ := h.2.1 m hm
  exact within_ratios hu hK hx ht hb (by rw [hc]; simp) (by rw [hw]; simp)
    (by exact_mod_cast hj)

/-- The degree affecting the shutter depends only on the fixed polynomial. -/
def degree (R : ℕ) (U : MvPolynomial (Key (arity V)) ℚ) :=
  (switchAt U (switchPoly R)).totalDegree

theorem motion {U : MvPolynomial (Key (arity V)) ℚ} {f : Payload V}
    (h : Transmits B k c D a R R U f u) (m) (hm : m ∈ u.support) :
    Within B k (extra V B k c R (degree (V := V) R U)) m := by
  obtain ⟨hu, hK, _, _, hb, hd, hj, hw, ht, hx⟩ := h.2.1 m hm
  exact within_ratios hu hK hx ht hb (by exact_mod_cast hd)
    (by unfold degree; exact_mod_cast hw) (by exact_mod_cast hj)

theorem nonneg_common (V : FI) (B : Band) (R : ℕ) (hk : 0 ≤ k) :
    0 ≤ common V B k R := by
  rintro (i | i)
  · exact Real.rpow_nonneg hk _
  · fin_cases i <;> simp [common, ratios, ordinary] <;> positivity

theorem nonneg_extra (V : FI) (B : Band) (R D : ℕ) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    0 ≤ extra V B k c R D := by
  have hf := zero_le_one.trans (code.arcFactor_one R c hc)
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rintro (i | i)
  · exact mul_nonneg hc (Real.rpow_nonneg hk _)
  · fin_cases i <;> simp [extra, ratios, code.binaryFactor, ramp] <;> positivity

end
end SectionConjecture.LogBound.PhysicalRatios
