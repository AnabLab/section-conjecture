import SectionConjecture.LogBound.Clipping.Naturality

/-!
# The gain of each cut

[A, §§D.9 and F.8], Appendix A. Work with differences
of lengths throughout. Individual full lengths need not
be finite at the macroscopic scale.
-/

namespace SectionConjecture.LogBound.Clipping

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Finite I]

open FullBand

variable {u x : FullBand B t I}

/-- The order and length portions of the activation edge. -/
structure Gain (u x : FullBand B t I) : Prop where
  le : u ≤ x
  len : x.length - u.length = algebraMap ℝ _ t.width

/-- The gain of a lower slice comes from the cold chord
formula for both endpoints. -/
theorem bottom (h : Activation.Edge u x) (s : t.Span) (w : 0 < (t.bottom s).width) :
    Gain (u.sliceLow s) (x.sliceLow s) := by
  have p := h.pure default
  rw [fullIn_default] at p
  have m := SeedGrid.lower_pure h
  refine ⟨full_le_full.mp ?_, ?_⟩
  · rw [full_sliceLow, full_sliceLow]
    exact inf_le_inf (full_le_full.mpr h.le) le_rfl
  · rw [← B.below_eq, ← full_length_sub, B.below_real, full_sliceLow, full_sliceLow,
      p.length_inf_anchor s.property.1 s.property.2,
      m.length_inf_anchor s.property.1 s.property.2, add_sub_add_left_eq_sub, ← mul_sub,
      sub_sub_sub_cancel_right, (SeedGrid.increments h).1, ← map_mul]
    change algebraMap ℝ _ ((s.val - t.l) / t.width * t.width) = _
    rw [div_mul_cancel₀ _ (of_bottom w).ne']
    rfl

/-- The gain of the upper slice is the complementary
increment, by valuation. -/
theorem top (h : Activation.Edge u x) (s : t.Span) (w : 0 < (t.top s).width) :
    Gain (u.sliceHigh s) (x.sliceHigh s) := by
  have p := h.pure default
  rw [fullIn_default] at p
  have m := SeedGrid.lower_pure h
  refine ⟨full_le_full.mp ?_, ?_⟩
  · rw [full_sliceHigh, full_sliceHigh]
    exact sup_le_sup (full_le_full.mpr h.le) le_rfl
  · rw [← B.below_eq, ← full_length_sub, B.below_real, full_sliceHigh, full_sliceHigh,
      Obj.length_sup, Obj.length_sup, add_sub_add_left_eq_sub,
      Obj.D_via_inf, Obj.D_via_inf, p.length_inf_anchor s.property.1 s.property.2,
      m.length_inf_anchor s.property.1 s.property.2]
    have len := (SeedGrid.increments h).1
    have eq : algebraMap ℝ (Ht B.deep.U) ((t.top s).width) =
        algebraMap ℝ _ t.width -
          algebraMap ℝ _ ((s.val - t.l) / t.width) * algebraMap ℝ _ t.width := by
      rw [← map_mul, div_mul_cancel₀ _ (of_top w).ne', ← map_sub]
      congr 1
      change t.u - s.val = (t.u - t.l) - (s.val - t.l)
      ring
    rw [eq, ← len, sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub,
      sub_sub_sub_cancel_right]
    rfl

end
end SectionConjecture.LogBound.Clipping
