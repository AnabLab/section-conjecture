import SectionConjecture.LogBound.ActivationPlane.Shear

/-!
# From a finite square in order to a radial limit

[A, §F.8], Appendix A, §23.8. In the two-test calculation
we know a finite upper bound for the square but initially
not its value. The full-band convention and the marker
tails identify the radial limit before the optimality argument.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm} {I : Type} [Fintype I]
variable {m : ∀ i, Meter (B.arena i)}

variable {u x : FullBand B t I} {z : BandFamily B t I}

/-- The two tails allow replacement of the marker by the
sharp step, opposite to the comparison in the one-test case. -/
theorem radial_limit (hK : B.Trace K) (hu : u.StepAt (fun _ => 0))
    (hz : z.Shows x) {c : ℝ} (he : u.sq x = algebraMap ℝ _ c) :
    Tendsto (fun p : α × ℕ =>
      dist (z.full p) ((radial p.2).step (B.arena p.1) t 0) ^ 2 / Real.log (K.height p.1))
      B.deep.U (𝓝 c) := by
  have h₀ : 0 ≤ c := by
    apply (algebraMap_strictMono (Ht B.U)).le_iff_le.mp
    rw [map_zero, ← he]
    exact FullBand.sq_nonneg ..
  obtain ⟨w, b, hw, htail⟩ := hu
  obtain ⟨C, hc⟩ := DigitBand.tail_bounds (ι := I) t.width b
  have q : z.full.sq w.full = algebraMap ℝ _ c := by
    rw [hz.full.sq_eq hw.full, Obj.sq_comm, FullBand.full_sq, he, Batch.below_real]
  have limit : Tendsto (fun p : α × ℕ =>
      dist (z.full p) (w.full p) ^ 2 / Real.log (K.height p.1)) B.deep.U (𝓝 c) := by
    refine (B.deep.eval_tendsto_iff.mp q).congr' (.of_forall fun p => ?_)
    change B.weight p.1 * dist (z.full p) (w.full p) ^ 2 =
      dist (z.full p) (w.full p) ^ 2 / Real.log (K.height p.1)
    rw [hK.weight, div_eq_inv_mul]
  rw [← Real.sq_sqrt h₀] at limit ⊢
  have hg : Tendsto (fun p : α × ℕ => K.height p.1) B.deep.U atTop :=
    K.grows.comp ((default : LimitStates.Inner α).rk B.U).tendsto
  refine SeedGrid.perturbed (C := C) hg (fun _ => dist_nonneg) (Real.sqrt_nonneg _) ?_ limit
  refine (default : LimitStates.Inner α).via_limit B.U ?_
  filter_upwards [htail] with i hi
  refine Eventually.of_forall fun n => ?_
  change |dist ((z i).rho n) ((radial n : DigitBand I).step (B.arena i) t 0) -
    dist ((z i).rho n) ((w i).rho n)| ≤ C
  have hb : dist ((w i).rho n) ((radial n : DigitBand I).step (B.arena i) t 0) ≤ C :=
    (hc le_rfl (StateSpace.caps_restrict (radial n) (w i)) 0).2.2
      (hi.low _) (hi.high _)
  rw [abs_sub_comm, dist_comm ((z i).rho n), dist_comm ((z i).rho n)]
  exact (abs_dist_sub_le _ _ ((z i).rho n)).trans hb

/-- The coordinate round on this same refinement of the full
band. The number of independent coordinates is the factor
in the cost lower bound. -/
theorem round (I : Type) [Fintype I] (hm : AsymptoticMeasurements B.U K.height m) :
    Round B.deep.U (fun p : α × ℕ => K.height p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (j : I) => ask (coordQ j)) := by
  have s := hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto
  refine ⟨s.grows, cost s.laws, Function.Embedding.refl I, 0, le_rfl, ?_⟩
  refine (default : LimitStates.Inner α).via_limit B.U (.of_forall fun i => ?_)
  exact (eventually_ge_atTop (seat (K.height i))).mono fun _ h =>
    coord_blocks (Straddles.radial' h)

/-- Interpret all the coordinate tests as a single play. -/
theorem plays (hm : AsymptoticMeasurements B.U K.height m)
    (h : ∀ j : I, Reads K m z (coordQ j)) :
    (round I hm).Plays t z.full :=
  ⟨.of_forall fun _ => (StateSpace.caps_restrict ..).lower, h⟩

/-- Recover the numerical lower bound for the actual full-band
square. Finiteness follows from locality, even at infinite mass. -/
theorem lower (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hu : u.StepAt (fun _ => 0)) (hz : z.Shows x) (hl : u.Local x)
    (h : ∀ j : I, Reads K m z (coordQ j)) :
    algebraMap ℝ _ ((Nat.card I : ℝ) * t.width ^ 2) ≤ u.sq x := by
  obtain ⟨_, ht, he⟩ := (plays hm h).floor
  have e : (Nat.card I : ℝ) * t.width ^ 2 ≤ (u.sq x).toReal :=
    le_of_tendsto_of_tendsto ht (radial_limit hK hu hz hl.lift_sq.symm) he
  exact ((algebraMap_strictMono (Ht B.U)).monotone e).trans_eq hl.lift_sq

/-- The lower bound is sharp precisely when we have a
winning play. Only the direction needed for uniqueness is used. -/
theorem win (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hu : u.StepAt (fun _ => 0)) (hz : z.Shows x)
    (h : ∀ j : I, Reads K m z (coordQ j))
    (he : u.sq x = algebraMap ℝ _ ((Nat.card I : ℝ) * t.width ^ 2)) :
    (round I hm).Wins t z.full :=
  ⟨plays hm h, radial_limit hK hu hz he⟩

/-- A pair of winning plays (for the same meter) gives zero
macroscopic square on the full band. -/
theorem near (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    {w : BandFamily B t I} {y : FullBand B t I}
    (hz : z.Shows x) (hw : w.Shows y)
    (hx : (round I hm).Wins t z.full) (hy : (round I hm).Wins t w.full) :
    x.full.sq y.full = 0 := by
  rw [← hz.full.sq_eq hw.full]
  apply OAI.Analysis.Scale.negligible_iff.mpr
  refine (hx.near hy).congr' (.of_forall fun p => ?_)
  change dist (z.full p) (w.full p) / √(Real.log (K.height p.1)) =
    √(B.weight p.1) * dist (z.full p) (w.full p)
  rw [hK.weight, Real.sqrt_inv, div_eq_inv_mul]

end
end SectionConjecture.LogBound.ActivationPlane
