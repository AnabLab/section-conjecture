import SectionConjecture.LogBound.SeedEstimates.ArrivalReceipt
import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves

/-!
# The paired note at one selected return

The two legs use the same arrival point, sector and turn. Transfer
the polarized frame back to the packet gauge, retaining the move
on the chosen return and the active estimate on the issued flag.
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
  {Ctr : Type z} {L : Ctr → Type v}

omit [Tangent.Current] in
private theorem regular_pair : ∀ᵂ M, ∀ [IndexWorld M]
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {x y : Sm (ixOf I)},
    ☆x.Regular → ☆y.Regular → Displaced.SeedRegular (Displaced.pairSeed x y) := by
  eventually M =>
  intro _ I _ _ _ x y x₀ y₀
  unfold Displaced.SeedRegular Displaced.pairSeed Displaced.tensSeed Displaced.dualSeed
  transfer [x₀, y₀]
  exact x₀.tensor y₀.dual

set_option maxHeartbeats 400000 in
theorem PairChart.active :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (c : Ctr) (l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      let data := LeafData.pair r t
      let y := data.note c l h
      let ν := data.ν
      ☆y.Regular ∧ S.PolarizedFrame y 0 (ν.E (pk c)) ∧
      Scale.pairHeight y ≤ (r.cost + r.cost : ℕ) ∧ ν.Y.move (pk c) h.turn = sailMove y ∧
      NearFlags (K := ★ℂ) (sharp S.k (d + 3)) (push (ν.Y.spin (pk c) h.sector).val (data.flag c h.s))
        (sailFlag y) := by
  eventually M =>
  intro _ _ _ S u i _ X pk measured r t c l β h b d o depth data y ν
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
  obtain ⟨a, rega⟩ := ‡arrival_receipt r.cert (t.step c l) (t.a c l) h hs ht t.limited
    (t.ready c l) (t.first_size c l) (t.first_hit c l)
  obtain ⟨b, regb⟩ := ‡arrival_receipt r.cert (t.step c l) (t.b c l) h hs ht t.limited
    (t.ready c l) (t.second_size c l) (t.second_hit c l)
  have A := ‡arrival_surface r.cert (pk c) (t.step c l) (t.a c l) h _ a (t.transport c l)
  have B := ‡arrival_surface r.cert (pk c) (t.step c l) (t.b c l) h _ b (t.transport c l)
  have pair := ‡Surface.tensor A (‡Surface.dual B)
  refine ⟨?_, ?_, pair.bound, pair.move, ?_⟩
  · exact ‡regular_pair (I := i.E) rega regb
  · have pol := pair.gloss
    rw [add_neg_cancel] at pol
    obtain ⟨g, fr, close⟩ := pol.frame
    exact ⟨pol.anti, pol.polar, g, fr, ((like_cx _ _).mpr (t.gauge c l)).trans close⟩
  · have A₀ := ‡arrival_blur d r.pick (pk c) (t.step c l) (t.a c l) h _ a depth
    have B₀ := ‡arrival_blur d r.pick (pk c) (t.step c l) (t.b c l) h _ b depth
    rw [← t.first_pin c l _ wet] at A₀
    rw [← t.second_pin c l _ wet] at B₀
    have active := A₀.tens B₀.dual (BoundLE.nonpos (neg_nonpos.mpr (by positivity)))
    rw [← push_dual, ← push_tens, pair.flag] at active
    exact active

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
