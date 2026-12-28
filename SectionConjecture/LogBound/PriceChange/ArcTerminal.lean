import SectionConjecture.LogBound.PriceChange.EntryCommon
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# Arc terminal costs at the growth of the packet

Trchoice 61–107. The motion and the repeated regular term use the same
growth estimate at different orders. The fixed frame is paid separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open PadicSchanuel FourierFrames Polylogarithm ScalarGates FullRows
open OperandCosts CostedLists
open scoped Classical BigOperators

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+} [DecidableEq L]

/-- Split the full ramp and pay all regular actions on the arc, leaving
the slopes of both budgets unchanged. -/
theorem arc_terminal {k H g Cr C₀ : ℝ} {m b r : ℕ}
    (c : PriceBounds.Cutoffs k (Flags.Amplitude.dyadic m) b r)
    (hk : 2 ≤ k) (hm : (2 : ℝ) ^ m ≤ k)
    (x y : L) (j n : ℕ) [NeZero n] (A : Type) [Fintype A]
    (w regular : GrowthBudget K e)
    (hx : n * j = (e x : ℕ)) (hy : n * j = (e y : ℕ))
    (hw : ∀ v σ, w.b v σ = unitCost v n A (2 ^ c.taylor) (e x) (e y) j j)
    (rt : PacketRates) (paid : rt.Paid k g)
    (hH : 1 ≤ H) (hmesh₁ : Real.log (e x : ℕ) ≤ rt.mesh * H)
    (hmesh₂ : Real.log (e y : ℕ) ≤ rt.mesh * H)
    (hframe : frameBound n A ≤ C₀)
    (extra : ℕ) (hCr : 1 ≤ Cr) (hcov : rt.Covers k ((extra : ℝ) * Cr))
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * k)) :
    let motion := rampPrice (2 ^ c.taylor) x y j n w
    (∃ fixed moving : GrowthBudget K e, motion = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = motion.h ∧ fixed.offset ≤ C₀ ∧
      moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving))) ∧
    (regular.dilate extra).offset ≤ g * ((1 + 2 ^ c.taylor) * k) ∧
    (∀ z, motion.slope z = w.slope z) ∧
    (∀ z, (regular.dilate extra).slope z = regular.slope z) := by
  intro motion
  obtain ⟨g₀, hg₀, hg, horders⟩ := paid.orders H hH
  obtain ⟨fixed, moving, he, hf, hh, hfixed, hmov⟩ :=
    rampPrice_split c hk hm x y j n A w hx hy hw hg₀ hH
      (horders (e x) (e y) hmesh₁ hmesh₂)
  have hlog : 0 ≤ Real.log (2 * (2 : ℝ) ^ c.moving) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))
  have hpar : 0 ≤ (2 : ℝ) ^ c.moving * H + Real.log (2 * 2 ^ c.moving) :=
    add_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (zero_le_one.trans hH)) hlog
  have hprice := (paid.copies hCr hcov).1
  have hk₀ : 0 ≤ k := zero_le_two.trans hk
  have slope : ∀ z, (rampPrice (2 ^ c.taylor) x y j n w).slope z = w.slope z := by
    intro z
    rw [GrowthBudget.slope, rampPrice_h]
    rfl
  refine ⟨⟨fixed, moving, he, hf, hh, hfixed.trans hframe,
    hmov.trans (mul_le_mul_of_nonneg_right hg hpar)⟩, ?_, slope, fun z => rfl⟩
  rw [dilate_offset]
  refine (mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprice
    (mul_nonneg (add_nonneg zero_le_one (pow_nonneg zero_le_two _)) hk₀)

end SectionConjecture.LogBound.PriceChange.TerminalBudget
