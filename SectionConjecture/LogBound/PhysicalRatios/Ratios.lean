import SectionConjecture.LogBound.Coding.ArcTransmission

/-!
# Exponent ratios on the physical output slots

Trperiod 878–935 and pocode 148–193. The time and point slots
have the same exponent bound. Keep the coefficients of the binary,
denominator, shutter and factorial slots separate. In particular,
the factorial slot has bounded exponent per unit of ramp degree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PhysicalRatios

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Scales PriceBounds MvPolynomial Coding Coding.OutputJets
open scoped Classical

variable {V : FI}

/-- Majorants per unit of ramp degree, before the physical relabelling. -/
def ratios (V : FI) (point binary den shutter fact : ℝ) : output V → ℝ :=
  Sum.elim (fun _ => point) ![point, binary, 1, den, shutter, fact]

/-- The ordinary family, independent of the shutter and denominator slots. -/
def common (V : FI) (B : Band) (k : ℝ) (R : ℕ) : output V → ℝ :=
  ratios V (k ^ B.τ₁) (ordinary B k) 0 0 R

/-- Either of the added changes, before taking the maximum of the two
fixed switch degrees. -/
def extra (V : FI) (B : Band) (k c : ℝ) (R D : ℕ) : output V → ℝ :=
  ratios V (c * ramp B k) (code.binaryFactor R c * ramp B k) (R + 1) D R

/-- Both the ramp cutoff and the stationary exponent ratios, on the
same exponent occurring in the encoder polynomial. -/
def Within (B : Band) (k : ℝ) (r : output V → ℝ) (m : Exponent (arity V)) : Prop :=
  0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
    ∀ j, (restrict V m j : ℝ) ≤ m .u * r j

variable {B : Band} {k c : ℝ} {m : Exponent (arity V)} {r r' : output V → ℝ}

theorem Within.mono (h : Within B k r m) (hr : r ≤ r') : Within B k r' m :=
  ⟨h.1, h.2.1, fun j => (h.2.2 j).trans (by gcongr; exact hr j)⟩

theorem within_ratios {x b d w f : ℝ} (h : 0 < m .u) (hK : m .u ≤ ⌈k ^ (4 * B.upper)⌉₊)
    (hx : ∀ i, (m (.x i) : ℝ) ≤ x * m .u) (ht : (m .t : ℝ) ≤ x * m .u)
    (hb : (m .b : ℝ) ≤ b * m .u) (hd : (m .c : ℝ) ≤ d * m .u)
    (hw : (m .w : ℝ) ≤ w * m .u) (hf : (m .j : ℝ) ≤ f * m .u) :
    Within B k (ratios V x b d w f) m := by
  refine ⟨h, hK, fun j => ?_⟩
  rw [mul_comm]
  rcases j with i | i
  · exact hx (.inl (Fintype.equivFin _ i))
  · fin_cases i
    · exact ht
    · exact hb
    · exact le_of_eq (one_mul _).symm
    · exact hd
    · exact hw
    · exact hf

end
end SectionConjecture.LogBound.PhysicalRatios
