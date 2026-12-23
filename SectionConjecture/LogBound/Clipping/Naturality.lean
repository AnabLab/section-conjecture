import SectionConjecture.LogBound.ActivationPlane.Diamond

/-!
# The marker and symmetry across temperature cuts

[A, §F.8], Appendix A. At each smaller interval the step
rules identify the marker. For the doubled and reflected
families, commute the cut with the symmetry pointwise.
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

/-- Cutting a step at a fixed position preserves that position. -/
theorem steps {x : ∀ t, FullBand B t I} {j : α → ℤ}
    (h : ∀ t, (x t).StepAt j) : Activation.Slices x where
  low t s _ := ((h t).sliceLow s).uniq (h _)
  high t s _ := ((h t).sliceHigh s).uniq (h _)

/-- Compatibility at both markers. -/
theorem markers (B : Batch α) [B.VanishingBatch] :
    Activation.Slices B.M ∧ Activation.Slices B.MC :=
  ⟨steps (fun t => (SeedGrid.marker B t).1), steps (fun t => (SeedGrid.marker B t).2)⟩

/-- Real doubling commutes with each cut. -/
theorem copies {x : ∀ t, FullBand B t I} (h : Activation.Slices x) :
    Activation.Slices (fun t => (x t).toComplex) where
  low t s w := by
    rw [← h.low t s w]
    exact ((x t).shows.toComplex.sliceLow s).eq_of_eventuallyEq
      (((x t).shows.sliceLow s).toComplex) (.of_forall fun i => by
        simp only [BandFamily.sliceLow, BandFamily.toComplex, StateSpace.toComplex,
          StateSpace.power, StateSpace.sliceLow_reindex, StateSpace.sliceLow_pile])
  high t s w := by
    rw [← h.high t s w]
    exact ((x t).shows.toComplex.sliceHigh s).eq_of_eventuallyEq
      (((x t).shows.sliceHigh s).toComplex) (.of_forall fun i => by
        simp only [BandFamily.sliceHigh, BandFamily.toComplex, StateSpace.toComplex,
          StateSpace.power, StateSpace.sliceHigh_reindex, StateSpace.sliceHigh_pile])

omit [Digit] [B.VanishingBatch] in
/-- Positivity of the lower width implies positivity of the original. -/
theorem of_bottom {s : t.Span} (hw : 0 < (t.bottom s).width) : 0 < t.width :=
  hw.trans_le (sub_le_sub s.property.2 le_rfl)

omit [Digit] [B.VanishingBatch] in
/-- Positivity of the upper width implies positivity of the original. -/
theorem of_top {s : t.Span} (hw : 0 < (t.top s).width) : 0 < t.width :=
  hw.trans_le (sub_le_sub_left s.property.1 _)

/-- Conjugation commutes with both cuts. Equality of the
conjugate family is needed only at positive width. -/
theorem reflection {x y : ∀ t, ComplexBand B t Unit} (h : Activation.Slices x)
    (e : ∀ t, 0 < t.width → y t = (x t).conj) : Activation.Slices y where
  low t s w := by
    rw [e t (of_bottom w), e _ w, ← h.low t s w]
    exact ((x t).shows.conj.sliceLow s).eq_of_eventuallyEq
      (((x t).shows.sliceLow s).conj) (.of_forall fun _ =>
        StateSpace.sliceLow_act s (conjMatrix_det_ne Unit) _)
  high t s w := by
    rw [e t (of_top w), e _ w, ← h.high t s w]
    exact ((x t).shows.conj.sliceHigh s).eq_of_eventuallyEq
      (((x t).shows.sliceHigh s).conj) (.of_forall fun _ =>
        StateSpace.sliceHigh_act s (conjMatrix_det_ne Unit) _)

end
end SectionConjecture.LogBound.Clipping
