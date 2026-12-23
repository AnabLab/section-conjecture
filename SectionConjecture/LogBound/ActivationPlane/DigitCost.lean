import SectionConjecture.LogBound.ActivationPlane.Corner
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.EndpointStability

/-!
# The digit residue on the real query

[A, §§F.5 and F.8], Appendix A and §23.8.
Apply the pinned digit residue estimate to the actual sequence
of finite restrictions. Take the inner limit on the fixed
window before passing to macroscopic lengths.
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
variable {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

open FullBand
variable {a : Activation B} {x : BandFamily B t Unit}

omit [Digit] in
/-- The one test occupies the entire distinguished residue
interval on its sole wire. -/
theorem slot_eq (n d : ℕ) :
    slot (radial n) (Function.Embedding.refl Unit) d = (Region.dark d).all Unit := by
  ext i : 1
  exact slot_on _ (Function.Embedding.refl Unit) d i

/-- The restricted slot of a radial state tends to the
canonical restriction in every fixed arena. -/
theorem slot_limit {A : Arena} [A.FlagInterpolation] [A.Fold]
    (y : StateSpace A t Unit) (d : ℕ) :
    Tendsto (fun n => A.length (slotState (Function.Embedding.refl Unit) d (y.rho n)))
      atTop (𝓝 (A.length (y.restrict ((Region.dark d).all Unit)))) := by
  have h := AmbientSpace.restrict_lim ((Region.dark d).all Unit)
    (StateSpace.lives y) (StateSpace.tendsto_rho y) (.of_forall fun _ => AmbientSpace.embed_lives _)
  refine (A.continuous_length.tendsto _ |>.comp h).congr' ?_
  filter_upwards [((Region.dark d).all Unit).eventually_radial] with n hn
  have he : slot (radial n) (Function.Embedding.refl Unit) d ≤ radial n := by
    rw [slot_eq]
    exact hn
  simp only [Function.comp_apply, slotState, dite_eq_left he]
  rw [← AmbientSpace.restrict_le_embed (t := t) he (y.rho n), slot_eq]

/-- The optimal real query has hot length on the seat window.
This is the exact residue conclusion in the pinned cost theorem. -/
theorem slot_cost (hm : AsymptoticMeasurements B.U K.height m)
    (h : Optimum B.U K.height m t reQ (fun i n => (x i).rho n)) :
    Tendsto (fun p : α × ℕ =>
        ((B.arena p.1).length (slotState (Function.Embedding.refl Unit)
          (seat (K.height p.1)) ((x p.1).rho p.2)) -
        t.u * Real.log ((Digit.val:ℝ) ^ seat (K.height p.1))) / Real.log (K.height p.1))
      (full B.U) (𝓝 0) := by
  let r := hm.season.realRound
  have win := (optimum_iff r _).mp h
  have room : ∀ᶠ p in full B.U, Blocks (Function.Embedding.refl Unit)
      (seat (K.height p.1)) 0 (B := radial p.2) (fun _ => ask reQ) := by
    rw [eventually_curry_iff]
    exact .of_forall fun i => (eventually_ge_atTop (seat (K.height i))).mono fun _ hn =>
      coord_blocks (Straddles.radial' hn)
  have q := (r.cost r.grows t _ _ _ _ _ le_rfl (seat_like r.grows) room _
    win.toPlays.weak).2.2.1 (.of_forall fun _ => (StateSpace.caps_restrict ..).upper)
  simpa using q

/-- The log scale of the actual residue. -/
def residue (K : LogScale B.U) (i : α) : Region := Region.dark (seat (K.height i))

omit [B.VanishingBatch] in
/-- The residue has endpoints minus one and zero in
macroscopic units. -/
theorem residue_box (hK : B.Trace K) : B.Box (residue K) (-1) 0 := by
  constructor
  · have h := ((seat_like K.grows).log K.grows).neg
    refine h.congr' (.of_forall fun i => ?_)
    simp only [residue, Region.dark_lo, Int.cast_neg, Int.cast_natCast, Real.log_pow,
      hK.weight, div_eq_inv_mul, neg_mul, mul_neg]
  · simp [residue, OAI.Analysis.Scale.AtDigit, Region.dark]

/-- Read the actual length in the order on the residue band,
including the inner limit in the definition of restriction. -/
theorem hot (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (l : x.Live) (h : Optimum B.U K.height m t reQ (fun i n => (x i).rho n)) :
    (x.obj.onBand (residue K)).length = algebraMap ℝ _ t.u := by
  have e := (slot_cost hm h).add
    ((((seat_like K.grows).log K.grows).comp (outer (l := B.U.toFilter))).const_mul t.u)
  rw [mul_one, zero_add] at e
  let len := fun p : α × ℕ => (B.arena p.1).length
    (slotState (Function.Embedding.refl Unit) (seat (K.height p.1)) ((x p.1).rho p.2))
  have s : B.deep.eval len = algebraMap ℝ _ t.u := by
    apply B.deep.eval_tendsto_iff.mpr
    refine (e.mono_left (deeper B)).congr' (.of_forall fun p => ?_)
    change (len p - t.u * _) / _ + t.u * (_ / _) = B.weight p.1 * len p
    rw [← mul_div_assoc, ← add_div, sub_add_cancel, hK.weight, div_eq_inv_mul]
  rw [FullBand.onBand, ← (l.shows.restrict _).length_eq, ← B.below_eq, Batch.below_real, ← s]
  exact ((default : LimitStates.Inner α).eq_of_tendsto B.toScale
    (x := len) (.of_forall fun i => slot_limit (x i) (seat (K.height i)))).symm

end
end SectionConjecture.LogBound.ActivationPlane
