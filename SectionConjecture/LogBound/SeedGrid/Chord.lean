import SectionConjecture.LogBound.SeedGrid.Marker

/-!
# The saturated marker edges

[A, §F.8], for the grid in Appendix A and §23.8.
The length upper estimate from §F.6 is applied to the original
states. The optimal distance forces equality in the chord
bound, which gives purity.
-/

namespace SectionConjecture.LogBound.SeedGrid

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Filter Topology

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Fintype I]
variable {x : BandFamily B t I} {y : FullBand B t I}

/-- Translate the length estimate before taking the limit.
The additive constant vanishes in these units. -/
theorem length_le (hK : B.Trace K) (hx : x.Live)
    {C : ℝ} (hl : ∀ᶠ i in B.U, (x i).length ≤ t.width * Real.log (K.height i) + C) :
    x.obj.length ≤ algebraMap ℝ _ t.width := by
  rw [← hx.shows.length]
  apply (B.eval_mono hl).trans_eq
  rw [B.eval_add, B.eval_const, add_zero]
  apply B.eval_tendsto_iff.mpr
  exact tendsto_const_nhds.congr' (.of_forall fun i => by
    dsimp only
    rw [mul_left_comm, hK.weight_log i, mul_one])

omit [B.VanishingBatch] in
/-- Remove a strictly positive real factor from the chord
inequality in the ring of macroscopic heights. -/
theorem chord (hw : 0 < t.width) {d : Ht B.U}
    (h : algebraMap ℝ _ (t.width ^ 2) ≤ algebraMap ℝ _ t.width * d) :
    algebraMap ℝ _ t.width ≤ d := by
  have hi : 0 ≤ algebraMap ℝ (Ht B.U) t.width⁻¹ := by
    simpa using (algebraMap_strictMono (Ht B.U) (inv_pos.mpr hw)).le
  have hh := mul_le_mul_of_nonneg_left h hi
  rwa [sq, map_mul, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hw.ne',
    map_one, one_mul, one_mul] at hh

/-- Given the two physical readings, the activated edge is
forced by the step comparison. -/
theorem edge (hy : y.StepAt (fun _ => 0)) (hw : 0 < t.width)
    {z : FullBand B t I} (ht : z.HasTail .high (fun _ => 0))
    (hs : y.sq z = algebraMap ℝ _ (t.width ^ 2))
    (hl : z.length ≤ algebraMap ℝ _ t.width) :
    Activation.Edge y z := by
  have le := hy.le_high ht (.of_forall fun _ => le_rfl)
  have ly : y.length = 0 := by
    rw [hy.length]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, B.eval_const]
  have e : z.length - y.length = algebraMap ℝ _ t.width :=
    le_antisymm (by rwa [ly, sub_zero]) (chord hw (hs.symm.trans_le (FullBand.sq_le_of_le le)))
  have l : y.Local z :=
    ⟨t.width, by rw [FullBand.le_iff.mp le, zero_add, FullBand.D_of_le le, e]⟩
  have sat : y.Saturated z := FullBand.Saturated.of_sq_ge le l (by rw [e, hs, sq, map_mul])
  exact ⟨sat.pure_iff.mp hy.pure, le, e, hs⟩

/-- Apply the chord argument to the exact outputs of the
uniform phase test, regardless of the chosen meter. -/
theorem bright_edge (hK : B.Trace K) (hy : y.StepAt (fun _ => 0)) (hw : 0 < t.width)
    (hx : x.Live) {m : ∀ i, Meter (B.arena i)} {q : Query I}
    {v : ∀ i, DepthState (B.arena i) I (K.height i)}
    (h : Bright B.U K.height m q v x) : Activation.Edge y x.obj := by
  obtain ⟨b, hv⟩ := h.visibility
  obtain ⟨C, hc⟩ := h.bounds
  exact edge hy hw ⟨x, b, hx.shows, .of_forall fun i => (hv i).2⟩
    (step_distance hK hx hy h.optimum) (length_le hK hx (hc.mono fun _ hi => hi.1))

end
end SectionConjecture.LogBound.SeedGrid
