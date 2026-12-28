import SectionConjecture.LogBound.OperandCosts.Idle

/-!
# Identity rows keeping the issued slots

A day outside the retained set must still have the original variable labels.
Use an identity row at every window, with a zero budget and with all the
original slots and phases. This works on either the arc or common alphabet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds OperandSheets OperandCosts
open scoped Classical

variable {D : Design} {h o m : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope}

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

namespace OperandSheets.Banks


variable {L : Type} [Fintype L] (e : L → ℕ+) (S : L → ℝ)
  (slot : L ↪ Fin o) (wind : L → ℕ+) (shift : L → Circle)

/-- A constant bank on the specified alphabet. -/
def idleAxes (D : Design) (h : ℕ) : Banks D h o where
  L := L
  K := ℚ
  e := e
  ι := algebraMap ℚ qbar
  S := S
  s := 0
  slot := slot
  wind := wind
  shift := shift
  X _ := Unit
  B _ := idleWire
  row _ :=
    { placement := ⟨fun _ => 1, fun _ _ => 1⟩
      last := fun _ => 1
      present := ∅
      future := ∅
      disjoint := by simp }


local notation "A₀" => idleAxes e S slot wind shift D h

/-- Unused variables require positive depth but carry no coefficients. -/
theorem idleAxes_fits (hk : 2 ≤ k) (b j : ℕ) (hh : 0 < h)
    (hS : ∀ l, 0 < S l)
    (hl : (D.pair.letters : ℝ) + 2 ≤ E.F) (hr : D.pair.scoreBound + M ≤ E.F) :
    (A₀).Fits hk b j M E := by
  have hi := idle_fits (o := o) hk b j hh hl hr
  refine ⟨hh, hS, ?_, hl, hr, hi.heat, hi.size, fun _ =>
    ⟨fun _ => GrowthBudget.carries_one _, fun _ => GrowthBudget.carries_one _⟩⟩
  rw [show (A₀).s.pit (A₀).S = 0 from depth_zero_right e S, mul_zero, mul_zero]
  exact mul_nonneg (units hk b j).R_pos.le (zero_le_one.trans E.one)

variable {F a s g H C₁ C₂ : ℝ} {B : Band}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

/-- With three zero budgets every offset and slope vanishes. The required depth
multiplier is then one at every price, so the plain floor `k ^ x ≤ g * S l` suffices. -/
private theorem idleAxes_parts (hF : (Fintype.card L : ℝ) ≤ F) (hk : 2 ≤ k) (hH : 0 ≤ H)
    (hg : 0 ≤ g) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    ∃ q : Parts (A₀) F H g C₁ C₂ c,
      ∀ (P x : ℝ) l, k ^ x ≤ g * S l → q.required P l * k ^ x ≤ 5 * g * S l := by
  have hz : (0 : GrowthBudget ℚ e).offset = 0 := by simp [GrowthBudget.offset]
  refine ⟨⟨0, 0, 0, hF, ?_, hz.le.trans h₁, hz.le.trans h₂, ?_⟩, fun P x l hl => ?_⟩
  · simp only [GrowthBudget.merge_zero]
    rfl
  · refine hz.le.trans (add_nonneg (mul_nonneg hg (add_nonneg (by positivity) ?_))
      (mul_nonneg hg (by positivity)))
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num)))
  · have hx := Real.rpow_pos_of_pos (zero_lt_two.trans_le hk) x
    calc _ = k ^ x := by simp [Parts.required, Parts.total, GrowthBudget.slope]
      _ ≤ 5 * g * S l := by linarith

/-- At a shared slot only the ordinary depth floor remains. -/
theorem idleAxes_common (hF : (Fintype.card L : ℝ) ≤ F) (hk : 2 ≤ k) (hH : 1 ≤ H)
    (hg : 1 ≤ g) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (depth : ∀ l, k ^ s ≤ g * S l) :
    Common (A₀) F H s g C₁ C₂ c := by
  obtain ⟨q, hq⟩ := idleAxes_parts (D := D) (h := h) (c := c) e S slot wind shift hF hk
    (zero_le_one.trans hH) (zero_le_one.trans hg) h₁ h₂
  exact ⟨q, fun l => hq H s l (depth l)⟩

/-- The lead list keeps its distinct time and non-time floors. -/
theorem idleAxes_lead (hF : (Fintype.card L : ℝ) ≤ F) (hk : 2 ≤ k) (hg : 1 ≤ g)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (time : Set L)
    (depth : ∀ l ∉ time, k ^ s ≤ g * S l)
    (clock : ∀ l ∈ time, k ^ a ≤ g * S l) :
    OperandCosts.Lead (A₀) F B a s g C₁ C₂ c := by
  obtain ⟨q, hq⟩ := idleAxes_parts (D := D) (h := h) (c := c) e S slot wind shift hF hk
    (zero_le_one.trans (ordinary_one B (one_le_two.trans hk))) (zero_le_one.trans hg) h₁ h₂
  exact ⟨q, time, fun l hl => hq _ s l (depth l hl), fun l hl => hq 1 a l (clock l hl)⟩

end OperandSheets.Banks
end
end SectionConjecture.LogBound
