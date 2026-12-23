import SectionConjecture.LogBound.PriceBounds.Caps

/-!
# A fixed format constant before the replica choice

§23.5, (23.1)–(23.3). Keep the exponential format invoice
at the fixed list depth and absorb the losses in the scale k.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {hk : 2 ≤ k} {b j : ℕ} {L : ℝ} {a : Suite hk b j}

variable {B : Band} {u N Z : ℝ}

/-- The fixed constants can absorb both the number of variables
and the presentation format. The varying threshold Z can pay for
two windows. G includes the possible polylogarithmic factors. -/
structure FormatBound (B : Band) (k u F N Z G : ℝ) : Prop where
  one : 1 ≤ F
  size : 0 ≤ N
  format : N ≤ F
  nonneg : 0 ≤ Z
  windows : Z ≤ F * (k ^ B.δ) ^ 2
  loss : G ^ 2 ≤ F * k ^ u

/-- A constant that works for both places, with the comparison
invoice of [S] kept explicit. -/
def constant (F : ℝ) := F * (5 * F) * (invoice F * (2 + F)) * (9 * F)

/-- The constant is an admissible majorant in the list. -/
theorem constant_nonneg (h : 1 ≤ F) : 0 ≤ constant F := by
  have := invoice_pos F
  unfold constant
  positivity

/-- Pay the fixed density factor, the threshold and the row
invoice once. -/
theorem FormatBound.invoiced (hk : 2 ≤ k) (h : FormatBound B k u F N Z G)
    (hD : L ≤ F) :
    L * (5 * Z) * (invoice N * (2 + N)) * charge G ≤
      RowTests.factor B k u (constant F) := by
  have hF := h.one
  have hZ := h.nonneg
  have hn := h.size
  have hi := invoice_pos N
  have hj := invoice_pos F
  calc
    _ ≤ F * (5 * (F * (k ^ B.δ) ^ 2)) * (invoice F * (2 + F)) * (9 * (F * k ^ u)) := by
      unfold charge
      have hw := h.windows
      have he := h.loss
      have hN := h.format
      have hm := invoice_monotone hN
      gcongr
    _ = _ := by unfold RowTests.factor constant; ring

/-- The upper arc row at the receiver, without the split
probability or the cost of the variable on the complex arc. -/
theorem FormatBound.localCharge (hk : 2 ≤ k) (h : FormatBound B k u F N Z G) :
    Z * RowMean.factor N * charge G ≤ RowTests.factor B k u (constant F) := by
  have hn := h.size
  have hi := one_le_invoice N
  have hz := h.nonneg
  have hr : RowMean.factor N ≤ 5 * (invoice N * (2 + N)) := by
    unfold RowMean.factor
    nlinarith
  refine le_trans ?_ (h.invoiced hk h.one)
  have hc : 0 ≤ charge G := by unfold charge; positivity
  apply mul_le_mul_of_nonneg_right _ hc
  exact (mul_le_mul_of_nonneg_left hr hz).trans_eq (by ring)

/-- Apply the cloud cutoff simultaneously over alternatives,
even if their dimensions and growth fields differ. -/
theorem uniform (hk : 2 ≤ k) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ (j : ℕ) (a : Suite hk b j) (H q G L F : ℝ) (B : Band) (u : ℝ),
      Rate k H q → Growth a H q G C → FormatBound B k u F a.N a.Z G →
      L ≤ F → a.Limit L q (RowTests.factor B k u (constant F)) := by
  filter_upwards [cloud hk C] with b hb
  intro j a H q G L F B u hr hg hf hD
  exact hb j a H q G L _ hr hg (hf.invoiced hk hD)

end
end SectionConjecture.LogBound.PriceBounds
