import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# The integral formula for the full band

[A, formula D7 and §E.8]. Use a single pair of full
representatives throughout the integral.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open FullBand Set
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
  {I : Type} [Finite I] {a b : FullBand B t I}

/-- A finite macroscopic defect in both directions passes to the
common full interval. -/
theorem neighbor (h : a.Local b) : a.full.Neighbor b.full := by
  obtain ⟨r, hr⟩ := h
  constructor <;> refine ⟨r, ?_⟩ <;> rw [full_D, ← B.below_real, B.below_le]
  · exact (le_add_of_nonneg_right (D_nonneg ..)).trans hr
  · exact (le_add_of_nonneg_left (D_nonneg ..)).trans hr

/-- The rate on the full interval represents the entire shifted
defect, without losing information by taking a real part. -/
theorem shifted (h : a.Local b) {s : ℝ} (hs : 0 ≤ s) :
    a.Dshift s b = algebraMap ℝ _ (a.full.rate b.full s) := by
  rw [← B.below_eq, ← full_Dshift _ _ hs, B.below_real]
  exact (((neighbor h).1.shift hs).lift).symm

/-- On the positive half-line the rates agree pointwise. -/
theorem rate (h : a.Local b) {s : ℝ} (hs : 0 ≤ s) :
    a.full.rate b.full s = (a.Dshift s b).toReal := by
  rw [shifted h hs, Ht.toReal_ofReal]

/-- Formula D7 on a local pair, pulled back from the finite
direction formula of LimitStates/Integration.lean. -/
theorem integral (a b : FullBand B t I) (h : a.Local b) :
    IntervalIntegrable (fun s => (a.Dshift s b).toReal) MeasureTheory.volume 0 t.width ∧
    (∀ s ∈ Icc (0 : ℝ) t.width, a.Dshift s b = algebraMap ℝ _ (a.Dshift s b).toReal) ∧
    a.sq b = algebraMap ℝ _
      (2 * ∫ s in 0..t.width, (a.Dshift s b).toReal + (b.Dshift s a).toReal) := by
  have hw := t.width_nonneg
  refine ⟨IntervalIntegrable.congr ?_ (Obj.integrable_rate (neighbor h).1 hw), ?_, ?_⟩
  · rw [uIoc_of_le hw]
    exact fun s hs => rate h hs.1.le
  · intro s hs
    rw [← rate h hs.1]
    exact shifted h hs.1
  rw [← B.below_eq, ← full_sq, B.below_real, (neighbor h).integral a.full_band b.full_band]
  apply congrArg (algebraMap ℝ _)
  apply congrArg (fun r : ℝ => 2 * r)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ t.u - t.l from hw)]
  intro s hs
  exact congrArg₂ (· + ·) (rate h hs.1) (rate h.symm hs.1)

/-- The full metric is the pullback of the original one for
every inner ultrafilter. Both squared distances are trimmed. -/
theorem fullDistance (a b : FullBand B t I) (u : Inner α) :
    rooted ((a.fullIn u).sq (b.fullIn u)) = B.belowIn u (rooted (a.sq b)) := by
  rw [fullIn_sq]
  obtain ⟨f, hf⟩ : a.sq b ∈ Set.range (trim B.U) := ⟨_, rfl⟩
  rw [← hf]
  have transfer {β : Type} {V : Ultrafilter β} (r : RK B.U V) :
      rooted (r.below (trim B.U f)) = r.below (rooted (trim B.U f)) := by
    rw [RK.below_trim, rooted_trim, rooted_trim, RK.below_trim]
  exact transfer (Inner.rk B.U u)

end
end SectionConjecture.LogBound.GridOrientations
