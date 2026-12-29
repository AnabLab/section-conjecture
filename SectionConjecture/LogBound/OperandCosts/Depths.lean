import SectionConjecture.LogBound.OperandSheets.Orders
import SectionConjecture.LogBound.MarkedCatalogue.MergedBudgets

/-!
# Depths from the three parts of a placed bank

Proof-PrescribedRows §§6–8. Check the slope and offset inequalities
before choosing the calibrated score margin.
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

variable {D : Design} {h o m : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
    {A : Banks D h o} {B : Band} {a s g H C₁ C₂ : ℝ}
    {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

/-- The moving and seed offsets can depend on the label. Only the
last gates may also use the terms growing with the two cutoffs. -/
structure Parts (A : Banks D h o) (F H g C₁ C₂ : ℝ)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) where
  point : GrowthBudget A.K A.e
  seed : GrowthBudget A.K A.e
  last : GrowthBudget A.K A.e
  count : (Fintype.card A.L : ℝ) ≤ F
  budget : A.s = point.merge (seed.merge last)
  moving : point.offset ≤ C₁
  fixed : seed.offset ≤ C₂
  terminal : last.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) +
    g * ((1 + 2 ^ c.taylor) * k)

namespace Parts

variable {F : ℝ} (q : Parts A F H g C₁ C₂ c)

/-- Sum of the three slope charges before merging. -/
def total (l : A.L) : ℝ := q.point.slope l + (q.seed.slope l + q.last.slope l)

/-- Depth required at one axis when a unit of depth pays `P`. -/
def required (P : ℝ) (l : A.L) : ℝ := max 1 (q.total l / (g * P))

end Parts

/-- Numerical ordinary test on the unregistered sheet. -/
def Common (A : Banks D h o) (F H s g C₁ C₂ : ℝ)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) : Prop :=
  ∃ q : Parts A F H g C₁ C₂ c, ∀ l, q.required H l * k ^ s ≤ 5 * g * A.S l

/-- Numerical lead test on the unregistered sheet. Only time axes
pay the time exponent and receive no ramp allowance. -/
def Lead (A : Banks D h o) (F : ℝ) (B : Band) (a s g C₁ C₂ : ℝ)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) : Prop :=
  ∃ (q : Parts A F (ordinary B k) g C₁ C₂ c) (time : Set A.L),
    (∀ l ∉ time, q.required (ordinary B k + ramp B k) l * k ^ s ≤ 5 * g * A.S l) ∧
    (∀ l ∈ time, q.required 1 l * k ^ a ≤ 5 * g * A.S l)

variable {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A : Banks (T.design b j ν y t) h o} (p : A.Fits hk b j M E)

theorem offsets (q : Parts A E.F H g C₁ C₂ c) :
    (p.registered T ν y t).block.Offsets H g C₁ C₂ c q.point (q.seed.merge q.last) :=
  GateBlock.Offsets.of_parts q.count q.budget q.moving q.fixed q.terminal

theorem ordinary_depths (hg : 0 < g) (hH : 0 < H) (hc : Common A E.F H s g C₁ C₂ c) :
    (p.registered T ν y t).block.Ordinary H s g C₁ C₂ c := by
  obtain ⟨q, hq⟩ := hc
  exact GateBlock.Ordinary.of_slopes (offsets T ν y t p q) hg hH q.total
    (GateBlock.slope_parts_le (v := (p.registered T ν y t).block) q.point q.seed q.last) hq

theorem lead_depths (hg : 0 < g) (hc : Lead A E.F B a s g C₁ C₂ c) :
    (p.registered T ν y t).block.Lead B a s g C₁ C₂ c := by
  obtain ⟨q, time, hs, ht⟩ := hc
  have hk' : 1 ≤ k := one_le_two.trans hk
  have hO : 0 < ordinary B k + ramp B k :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (ordinary_one B hk'))
      (Real.rpow_nonneg (zero_le_one.trans hk') _)
  exact GateBlock.Lead.of_slopes (offsets T ν y t p q) hg hO time q.total
    (GateBlock.slope_parts_le (v := (p.registered T ν y t).block) q.point q.seed q.last) hs (by
      simp only [Parts.required, mul_one] at ht
      exact ht)

end
end SectionConjecture.LogBound.OperandCosts
