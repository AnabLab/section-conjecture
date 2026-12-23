import SectionConjecture.LogBound.PriceBounds.Payments

/-!
# A common format for a finite list

§23.5–8, (23.1)–(23.3) and Lemma 22.4. The threshold loss
is chosen after all parameters of the fixed list.
-/

namespace SectionConjecture.LogBound.CostedLists

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales PriceBounds

variable {k q D T H G F C W : ℝ}

/-- Constants fixed for an entire list, including the box,
format and threshold factors, with a polylogarithmic envelope. -/
structure Envelope where
  F : ℝ
  C : ℝ
  degree : ℕ
  one : 1 ≤ F
  nonneg : 0 ≤ C

namespace Envelope

variable (e : Envelope) {B : Band} {s a u : ℝ}

/-- This is the one constant recorded before the loss exponent
and independent of the arithmetic scale. -/
def cost := PriceBounds.constant e.F

/-- Nonnegativity of the constant in the prescription. -/
theorem cost_nonneg : 0 ≤ e.cost := constant_nonneg e.one

/-- The loss exponent only affects the point at which the scale
is large enough for the prescribed list. -/
def Ready (B : Band) (k u : ℝ) := Large B k u e.F e.C e.degree

/-- Fixed-list uniformity along an arbitrary sequence of scales. -/
theorem ready (B : Band) {K : ℕ → ℝ} (hk : Tendsto K atTop atTop) (hu : 0 < u) :
    ∀ᶠ i in atTop, e.Ready B (K i) u :=
  hk.eventually (large B e.one e.nonneg e.degree hu)

/-- The scalar trace and the minor test are allowed the same
window and polylogarithmic factors as the scored rows. -/
def Scalar (k s W : ℝ) :=
  ∃ Z G : ℝ, Size k s e.F e.C e.degree 1 Z G ∧ W ≤ Z * G ^ 2

variable {e}

/-- Charge an unconditioned scalar before passing to the common
law. The bound does not require a new bad event for each mark. -/
theorem Scalar.le (hk : 2 ≤ k) (hr : e.Ready B k u) (ha : B.admits a s)
    (h : e.Scalar k s W) : W ≤ RowTests.factor B k u e.cost := by
  obtain ⟨Z, G, hG, hW⟩ := h
  refine hW.trans (le_trans ?_ (hG.pointwise hk hr ha).2)
  have hz := hG.threshold
  have hi : 1 ≤ RowMean.factor 1 := by
    unfold RowMean.factor
    linarith [invoice_pos 1]
  exact mul_le_mul (le_mul_of_one_le_right hz hi)
    (show G ^ 2 ≤ charge G from le_mul_of_one_le_left (by positivity) (by norm_num))
    (sq_nonneg _) (by positivity)

end Envelope

end
end SectionConjecture.LogBound.CostedLists
