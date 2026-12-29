import SectionConjecture.LogBound.OperandCosts.Depths

/-!
# Slopes and offsets at the two cutoff orders

Trchoice 34–107 and 165–206, addendum Proposition 44. The four costs on an axis can use
different reindexing factors. The two terminal costs are merged before adding their slope
to the point and seed slopes. The internal H calculation (trmean 190–202) drops both.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples
open OperandSheets
open Scales PriceBounds

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {D : Design} {h o m : ℕ} {k : ℝ} {b j : ℕ}
    {A : Banks D h o} {B : Band} {a s g H C₁ C₂ : ℝ}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

variable {F X Y S v : ℝ}

/-- The price of one contribution on an axis, allowing the depth and its slope allowance
to be rescaled by a common factor. -/
def AxisCharge (g X Y v S : ℝ) : Prop :=
  ∃ d : ℝ, 1 ≤ d ∧ PriceBounds.Axis g (d * X) (d * Y) v S

/-- An estimate at the original depth needs no rescaling. -/
theorem AxisCharge.of_axis (h : PriceBounds.Axis g X Y v S) : AxisCharge g X Y v S :=
  ⟨1, le_rfl, by simpa only [one_mul] using h⟩

/-- The extra archimedean unit is paid only once under reindexing. -/
theorem AxisCharge.reindex (h : AxisCharge g X Y v S) {r v' : ℝ}
    (hr : 1 ≤ r) (hv : v' ≤ r * v) : AxisCharge g X Y v' (r * S) := by
  obtain ⟨d, hd, a⟩ := h
  have hp := zero_lt_one.trans_le hr
  refine ⟨r * d, one_le_mul_of_one_le_of_one_le hr hd, ⟨?_, ?_, ?_⟩⟩
  · rw [mul_assoc]
    exact mul_pos hp a.pos
  · calc
      _ ≤ r * (v + 1) := by linarith only [hv, hr]
      _ ≤ r * (g * (d * X)) := mul_le_mul_of_nonneg_left a.slope hp.le
      _ = _ := by ring
  · rw [mul_assoc, mul_left_comm g r]
    exact mul_le_mul_of_nonneg_left a.depth hp.le

/-- One charge pays the depth floor and its own contribution to the normalized slope. -/
theorem AxisCharge.bound (h : AxisCharge g X Y v S)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) :
    Y ≤ g * S ∧ v / (g * X) * Y ≤ g * S := by
  obtain ⟨d, hd, a⟩ := h
  refine ⟨(le_mul_of_one_le_left hY.le hd).trans a.depth, le_trans ?_ a.depth⟩
  apply mul_le_mul_of_nonneg_right _ hY.le
  apply (div_le_iff₀ (mul_pos hg hX)).mpr
  rw [mul_left_comm d g]
  exact (le_add_of_nonneg_right zero_le_one).trans a.slope

/-- The budget before registration. The two terminal contributions come from the moving
and Taylor orders respectively. Each offset is measured in the original coefficient field. -/
structure Charges (A : Banks D h o) (F H g C₁ C₂ : ℝ)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) where
  point : GrowthBudget A.K A.e
  seed : GrowthBudget A.K A.e
  motion : GrowthBudget A.K A.e
  taylor : GrowthBudget A.K A.e
  count : (Fintype.card A.L : ℝ) ≤ F
  budget : A.s = point.merge (seed.merge (motion.merge taylor))
  first : point.offset ≤ C₁
  second : seed.offset ≤ C₂
  moving : motion.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving))
  scalar : taylor.offset ≤ g * ((1 + 2 ^ c.taylor) * k)

namespace Charges

variable (q : Charges A F H g C₁ C₂ c)

/-- The costs to use in the ordinary and lead comparisons, with a single terminal budget. -/
def parts : Parts A F H g C₁ C₂ c where
  point := q.point
  seed := q.seed
  last := q.motion.merge q.taylor
  count := q.count
  budget := q.budget
  moving := q.first
  fixed := q.second
  terminal := by
    rw [offset_merge]
    exact add_le_add q.moving q.scalar

/-- The four estimates before merging. Each cost can use its own scale on this axis. -/
def Pays (l : A.L) (X Y : ℝ) : Prop :=
  AxisCharge g X Y (q.point.slope l) (A.S l) ∧
  AxisCharge g X Y (q.seed.slope l) (A.S l) ∧
  AxisCharge g X Y (q.motion.slope l) (A.S l) ∧
  AxisCharge g X Y (q.taylor.slope l) (A.S l)

/-- Four slope payments and the depth floor suffice, including when a single charge
dominates the others. -/
theorem required_le (l : A.L) (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y)
    (u : q.Pays l X Y) : q.parts.required X l * Y ≤ 5 * g * A.S l := by
  obtain ⟨hp, hs, hm, ht⟩ := u
  obtain ⟨floor, h₁⟩ := hp.bound hg hX hY
  have h₂ := (hs.bound hg hX hY).2
  have h₃ := (hm.bound hg hX hY).2
  have h₄ := (ht.bound hg hX hY).2
  have h₅ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (slope_merge_le q.motion q.taylor l) (mul_pos hg hX).le) hY.le
  have hn := hY.trans_le floor
  rw [Parts.required, max_mul_of_nonneg _ _ hY.le, one_mul]
  refine max_le (by linarith only [floor, hn]) ?_
  change (q.point.slope l + (q.seed.slope l + (q.motion.merge q.taylor).slope l)) /
    (g * X) * Y ≤ _
  rw [add_div, add_div, add_mul, add_mul]
  rw [add_div, add_mul] at h₅
  linarith only [h₁, h₂, h₃, h₄, h₅, hn]

/-- Ordinary depth from the four charges at the common height. -/
theorem common (hk : 2 ≤ k) (hg : 0 < g) (hH : 0 < H)
    (u : ∀ l, q.Pays l H (k ^ s)) : Common A F H s g C₁ C₂ c :=
  ⟨q.parts, fun l => q.required_le l hg hH
    (Real.rpow_pos_of_pos (zero_lt_two.trans_le hk) s) (u l)⟩

/-- Lead depth at the two different prices. Time has height one and receives no ramp. -/
theorem lead (q : Charges A F (ordinary B k) g C₁ C₂ c)
    (hk : 2 ≤ k) (hg : 0 < g) (time : Set A.L)
    (other : ∀ l ∉ time, q.Pays l (ordinary B k + ramp B k) (k ^ s))
    (clock : ∀ l ∈ time, q.Pays l 1 (k ^ a)) : Lead A F B a s g C₁ C₂ c := by
  have h₁ := one_le_two.trans hk
  have h₂ := zero_lt_one.trans_le h₁
  have hX : 0 < ordinary B k + ramp B k :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (ordinary_one B h₁))
      (Real.rpow_nonneg h₂.le _)
  exact ⟨q.parts, time,
    fun l hl => q.required_le l hg hX (Real.rpow_pos_of_pos h₂ s) (other l hl),
    fun l hl => q.required_le l hg zero_lt_one (Real.rpow_pos_of_pos h₂ a) (clock l hl)⟩

/-- The internal comparison keeps the point and seed and has neither last action.
Use the same upper bounds on their offsets as in the main comparison, or larger ones. -/
def internal (point seed : GrowthBudget A.K A.e)
    (count : (Fintype.card A.L : ℝ) ≤ F) (budget : A.s = point.merge seed)
    (hp : point.offset ≤ C₁) (hs : seed.offset ≤ C₂)
    (hk : 2 ≤ k) (hg : 0 < g) (hH : 0 < H) : Charges A F H g C₁ C₂ c where
  point := point
  seed := seed
  motion := 0
  taylor := 0
  count := count
  budget := by simpa only [GrowthBudget.merge_zero] using budget
  first := hp
  second := hs
  moving := by
    have hlog : 0 ≤ Real.log (2 * 2 ^ c.moving) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))
    have hz : (0 : GrowthBudget A.K A.e).offset = 0 := by simp [GrowthBudget.offset]
    rw [hz]
    positivity
  scalar := by
    have hk' := zero_lt_two.trans_le hk
    have hz : (0 : GrowthBudget A.K A.e).offset = 0 := by simp [GrowthBudget.offset]
    rw [hz]
    positivity

/-- On the internal H bank the two terminal slope charges vanish. -/
theorem internal_common (point seed : GrowthBudget A.K A.e)
    (count : (Fintype.card A.L : ℝ) ≤ F) (budget : A.s = point.merge seed)
    (hp : point.offset ≤ C₁) (hs : seed.offset ≤ C₂)
    (hk : 2 ≤ k) (hg : 0 < g) (hH : 0 < H)
    (u : ∀ l, AxisCharge g H (k ^ s) (point.slope l) (A.S l) ∧
      AxisCharge g H (k ^ s) (seed.slope l) (A.S l)) : Common A F H s g C₁ C₂ c := by
  refine (internal (c := c) point seed count budget hp hs hk hg hH).common hk hg hH ?_
  intro l
  obtain ⟨hl, hr⟩ := u l
  have hz : AxisCharge g H (k ^ s) ((0 : GrowthBudget A.K A.e).slope l) (A.S l) := by
    obtain ⟨d, hd, h⟩ := hl
    refine ⟨d, hd, h.pos, ?_, h.depth⟩
    exact (add_le_add (show (0 : GrowthBudget A.K A.e).slope l ≤ point.slope l from
      by simpa [GrowthBudget.slope] using point.slope_nonneg l) le_rfl).trans h.slope
  exact ⟨hl, hr, hz, hz⟩

end Charges

end
end SectionConjecture.LogBound.OperandCosts
