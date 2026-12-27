import SectionConjecture.LogBound.SeedEstimates.LandingChart
import SectionConjecture.LogBound.SeedEstimates.DisplacedGauge
import SectionConjecture.LogBound.SeedEstimates.ArrivalAcross

/-!
# The active note at the diagonal lift

Keep the packet gauge and the spun analytic flags. Both moves use
the reference family normalized by its turn-zero value.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree MatrixApprox
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

variable [Tangent.Current]

open Transport.Scale
universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {L : Type v}

omit [Tangent.Current] in
private theorem landing_regular_pair : ∀ᵂ M, ∀ [IndexWorld M]
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {x y : Sm (ixOf I)},
    ☆x.Regular → ☆y.Regular → Displaced.SeedRegular (Displaced.pairSeed x y) := by
  eventually M =>
  intro _ I _ _ _ x y x₀ y₀
  unfold Displaced.SeedRegular Displaced.pairSeed Displaced.tensSeed Displaced.dualSeed
  transfer [x₀, y₀]
  exact x₀.tensor y₀.dual

set_option maxHeartbeats 400000 in
theorem LandingChart.active :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : LandingChart r p L) (l : L)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      let data := t.data
      let y := data.note () l h
      let ν := data.ν
      ☆y.Regular ∧ S.PolarizedFrame y 0 (ν.E p) ∧
      Scale.pairHeight y ≤ (r.cost + r.cost : ℕ) ∧ ν.Y.move p h.turn = sailMove y ∧
      NearFlags (K := ★ℂ) (sharp S.k (d + 3)) (push (ν.Y.spin p h.sector).val (data.flag () h.s))
        (sailFlag y) := by
  eventually M =>
  intro _ _ _ S u i _ X p measured r t l β h b d o depth data y ν
  have := o.giant
  have := o.giant'
  have hk := o.giant.huge
  have hs := hk.rpow_of_st o.generic.pos
  have : Giant (sExp S.k) := ⟨hk.exp⟩
  have hC : (1 : ★ℝ) ≤ S.C := by
    refine le_trans ?_ depth
    have : (0 : ★ℝ) ≤ (d : ★ℝ) := Nat.cast_nonneg d
    push_cast
    linarith
  have ht : Huge (S.C * S.k) := fun n => (hk n).trans_le (le_mul_of_one_le_left hk.nonneg hC)
  have wet : InSmallDisc (Poly S.k) h.s := by
    have cost : Holds (vague S.k β 1) h.s := by
      have c0 : Cost (swell S.k β) (-1) (S.rs β) := by
        rw [Scale.rs, RealAPI.exp_neg]
        exact Transport.Scale.Good.inv_price o.meter.gap.upper
      exact c0.of_le h.radius.le
    exact ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans
      o.jump.lift.mist) (ComplexAPI.cnorm_nonneg _) cost
  obtain ⟨a, rega⟩ := ‡arrival_receipt r.cert (t.step l) (t.a l) h hs ht t.limited
    (t.ready l) (t.first_size l) (t.first_hit l)
  obtain ⟨b, regb⟩ := ‡arrival_receipt r.cert (t.step l) (t.b l) h hs ht t.limited
    (t.ready l) (t.second_size l) (t.second_hit l)
  have A := ‡arrival_surface_across r.cert p (t.step l) (t.a l) h _ a (t.diagonal l)
  have B := ‡arrival_surface_across r.cert p (t.step l) (t.b l) h _ b (t.diagonal l)
  have pair := ‡Surface.tensor A (‡Surface.dual B)
  refine ⟨?_, ?_, pair.bound, (arrival_pair_across _ p h).trans pair.move, ?_⟩
  · exact ‡landing_regular_pair (I := i.E) rega regb
  · have pol := pair.gloss
    rw [add_neg_cancel] at pol
    obtain ⟨g, fr, close⟩ := pol.frame
    have gauge := ‡(PairLift.gauge_at (H := H) (j := j) (W := W) (V := V))
      r p (t.step l) t.depth hC t.paid t.limited (t.ready l)
    exact ⟨pol.anti, pol.polar, g, fr, ((like_cx _ _).mpr gauge).trans close⟩
  · have A₀ := ‡arrival_blur d r.pick p (t.step l) (t.a l) h _ a depth
    have B₀ := ‡arrival_blur d r.pick p (t.step l) (t.b l) h _ b depth
    rw [← t.first_pin l _ wet] at A₀
    rw [← t.second_pin l _ wet] at B₀
    have active := A₀.tens B₀.dual (BoundLE.nonpos (neg_nonpos.mpr (by positivity)))
    rw [← push_dual, ← push_tens, pair.flag] at active
    exact active

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
