import SectionConjecture.LogBound.SeedGrid.Order

/-!
# Measuring the phase distance from a marker

[A, §§E.8 and F.8], used for the grid in Appendix A, §23.8.
The optimality statement uses a sharp step on each finite band.
We need the actual marker at the level of macroscopic order.
The two tails of a step representative give a bound uniform
in the radial index.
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

/-- Both systems of markers admit representatives with two
uniform tails at zero. -/
theorem marker (B : Batch α) [B.VanishingBatch] (t : Therm) :
    (B.M t).StepAt (fun _ => 0) ∧ (B.MC t).StepAt (fun _ => 0) := by
  suffices h : (B.M t).StepAt (fun _ => 0) from ⟨h, h.toComplex⟩
  have l : (B.marker t).Live :=
    FullBand.maxwell_live (.of_forall fun _ => StateSpace.localized_marker)
      (.of_forall fun _ => StateSpace.rmaxwell_marker)
  obtain ⟨d, _, hd⟩ := StateSpace.marker_bounds t.width
  refine ⟨B.marker t, d, l.shows, .of_forall fun i => ?_⟩
  obtain ⟨_, lo, hi, -⟩ := hd (A := B.arena i) (t := t) le_rfl
  exact ⟨lo, hi⟩

omit [Digit] in
/-- A bounded change of the distances leaves the limit of the
normalized squares unchanged. -/
theorem perturbed {β : Type} {l : Filter β} {u v k : β → ℝ} {C T : ℝ}
    (hk : Tendsto k l atTop) (hu : ∀ i, 0 ≤ u i) (ht : 0 ≤ T)
    (hv : ∀ᶠ i in l, |v i - u i| ≤ C)
    (h : Tendsto (fun i => u i ^ 2 / Real.log (k i)) l (𝓝 (T ^ 2))) :
    Tendsto (fun i => v i ^ 2 / Real.log (k i)) l (𝓝 (T ^ 2)) := by
  have e : Tendsto (fun i => u i / √(Real.log (k i))) l (𝓝 T) := by
    simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hu _), Real.sqrt_sq ht] using
      h.sqrt
  have f : Tendsto (fun i => v i / √(Real.log (k i))) l (𝓝 T) := by
    apply (tendsto_iff_dist_tendsto_zero ..).mpr
    have g := (tendsto_iff_dist_tendsto_zero ..).mp e
    have b := (faint_const hk C).add g
    rw [zero_add] at b
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ b
    filter_upwards [hv] with i hi
    refine (dist_triangle _ _ _).trans (add_le_add_left ?_ _)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _)
  refine (f.pow 2).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 1)] with i hi
  rw [div_pow, Real.sq_sqrt (Real.log_pos hi).le]

/-- The step distance in the phase tests becomes the distance
in order to *any* marker with the prescribed tails. -/
theorem step_distance (hK : B.Trace K) (hx : x.Live) (hy : y.StepAt (fun _ => 0))
    {m : ∀ i, Meter (B.arena i)} {q : Query I}
    (h : Optimum B.U K.height m t q (fun i n => (x i).rho n)) :
    y.sq x.obj = algebraMap ℝ _ (t.width ^ 2) := by
  obtain ⟨z, b, hz, htail⟩ := hy
  obtain ⟨C, hc⟩ := DigitBand.tail_bounds (ι := I) t.width b
  have hl : B.deep.U.toFilter ≤ full B.U := by
    intro s hs
    exact (default : LimitStates.Inner α).via_limit B.U (eventually_curry_iff.mp hs)
  have hg : Tendsto (fun p : α × ℕ => K.height p.1) B.deep.U atTop :=
    K.grows.comp ((default : LimitStates.Inner α).rk B.U).tendsto
  have limit : Tendsto (fun p : α × ℕ =>
      dist (x.full p) (z.full p) ^ 2 / Real.log (K.height p.1)) B.deep.U (𝓝 (t.width ^ 2)) := by
    refine perturbed (C := C) hg (fun _ => dist_nonneg) t.width_nonneg ?_
      (h.distance.mono_left hl)
    refine (default : LimitStates.Inner α).via_limit B.U ?_
    filter_upwards [htail] with i hi
    refine Eventually.of_forall fun n => ?_
    change |dist ((x i).rho n) ((z i).rho n) - dist ((x i).rho n)
      ((radial n : DigitBand I).step (B.arena i) t 0)| ≤ C
    have hb : dist ((z i).rho n) ((radial n : DigitBand I).step (B.arena i) t 0) ≤ C :=
      (hc le_rfl (StateSpace.caps_restrict (radial n) (z i)) 0).2.2
        (hi.low _) (hi.high _)
    rw [dist_comm ((x i).rho n), dist_comm ((x i).rho n)]
    exact (abs_dist_sub_le _ _ ((x i).rho n)).trans hb
  rw [← B.below_eq, ← FullBand.full_sq, Batch.below_real, Obj.sq_comm,
    ← hx.shows.full.sq_eq hz.full]
  apply B.deep.eval_tendsto_iff.mpr
  refine limit.congr' (.of_forall fun p => ?_)
  change _ = B.weight p.1 * _
  rw [hK.weight, div_eq_inv_mul]

end
end SectionConjecture.LogBound.SeedGrid
