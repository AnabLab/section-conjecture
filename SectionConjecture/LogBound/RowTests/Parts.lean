import SectionConjecture.LogBound.RowCost.Uniform

/-!
# Individual contributions to the list of row estimates

Section 23.5, equations (23.1)–(23.3) and Lemma 22.4
(`lem:fixed5`). Charge the split-sheet density of Proposition
12.1 exactly once, and only against the common-place estimate.
The bad minor bound in §17.3 can use a smaller part of (23.2).
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open RowCost Scales

variable {B : Band} {k u C : ℝ} (x : Input B k u)

/-- The scale before multiplying by any presentation, window
or conditioning factor in (23.1). -/
def base := k⁻¹ + (k ^ (2 * B.τ₁) * x.H + k ^ (6 * B.upper)) / k ^ x.s

/-- The source of the error, including the matched internal
entry as a common row, distinct from the moving trace. -/
inductive Kind where
  | common
  | complex
  | receiver
  | trace
  | minor

/-- The unconditioned cost at a specified source. -/
def part : Kind → ℝ
  | .common => k ^ x.a * base x
  | .complex => arch B k x.a x.s
  | .receiver => localBound B k x.a x.s
  | .trace => x.internal
  | .minor => k ^ (-9 * B.upper)

/-- Density factor of (12.3). Bounded factors from fixed ground
fields and the complex working event are handled separately. -/
def density : Kind → ℝ
  | .common => k ^ x.e / x.ρ
  | _ => 1

/-- Split off both allowed window factors and the subpower loss
besides those already included in the sheet and reduction counts. -/
def factor (B : Band) (k u C : ℝ) := C * ((k ^ B.δ) ^ 2 * k ^ u)

/-- Conditioning a matched row gives exactly the first quantity
in (23.1). All other entries have no such factor. -/
theorem part_le (hk : 1 ≤ k) (t : Kind) : density x t * part x t ≤ x.total := by
  have h : 0 < k := zero_lt_one.trans_le hk
  have hH := zero_lt_one.trans_le x.height
  have hp := x.positive
  have hb : 0 ≤ common B k x.a x.s x.H x.ρ x.e := by unfold common; positivity
  have ha : 0 ≤ arch B k x.a x.s := by unfold arch; positivity
  have hr : 0 ≤ localBound B k x.a x.s := by unfold localBound; positivity
  have ht : 0 ≤ x.internal := by unfold Input.internal; positivity
  unfold Input.total
  cases t with
  | common =>
    apply le_trans _ (show common B k x.a x.s x.H x.ρ x.e ≤ _ by linarith)
    rw [density, part, base, common, Real.rpow_add h]
    exact le_of_eq (by ring)
  | complex | receiver | trace => simp only [density, part, one_mul]; linarith
  | minor =>
    have hu : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
    have hm : k ^ (-9 * B.upper) ≤ (k ^ x.a)⁻¹ := by
      rw [← Real.rpow_neg h.le]
      apply Real.rpow_le_rpow_of_exponent_le hk
      linarith [x.admitted.1.2]
    have he : (k ^ x.a)⁻¹ ≤ arch B k x.a x.s := by
      unfold arch
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    simp only [density, part, one_mul]
    linarith

variable {x} {L b : ℝ}

/-- Split the bound for a given first moment b into its
unconditioned estimate and the loss L of its actual marginal.
D accounts for the fixed part of the conditioning. -/
def Estimate (x : Input B k u) (C L b : ℝ) : Prop :=
  ∃ (t : Kind) (D : ℝ), 0 ≤ D ∧ L ≤ D * density x t ∧
    D * b ≤ factor B k u C * part x t

/-- Before taking any supremum, every individual conditioned
moment is paid by the very same allowance. -/
theorem Estimate.le (h : Estimate x C L b) (hk : 1 ≤ k) (hC : 0 ≤ C)
    (hb : 0 ≤ b) : L * b ≤ amount x C := by
  obtain ⟨t, D, -, hL, hd⟩ := h
  have hp := zero_lt_one.trans_le hk
  have hρ := x.positive
  have ht : 0 ≤ density x t := by cases t <;> simp only [density] <;> positivity
  calc
    _ ≤ D * density x t * b := mul_le_mul_of_nonneg_right hL hb
    _ = density x t * (D * b) := by ring
    _ ≤ density x t * (factor B k u C * part x t) :=
      mul_le_mul_of_nonneg_left hd ht
    _ = factor B k u C * (density x t * part x t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (part_le x hk t)
      (show 0 ≤ factor B k u C by unfold factor; positivity)

end
end SectionConjecture.LogBound.RowTests
