import SectionConjecture.LogBound.SeedEstimates.LandingPrice
import SectionConjecture.LogBound.SeedEstimates.SelectedAt
import SectionConjecture.LogBound.SeedEstimates.LandingActive
import SectionConjecture.LogBound.SeedEstimates.DisplacedCasts

/-!
# Both flags on the displaced diagonal

The analytic variation now starts on the very same fibre as the grading.
There is no comparison of dormant flags between different centres.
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

universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {L : Type v}

local instance : HodgeMetric.Rules := HodgeMetric.rules

theorem LandingChart.quiet :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : LandingChart r p L) (_l : L)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      let data := t.data
      let ν := data.ν
      let g := ν.Y.spin p h.sector
      Both (Poly S.k) g →
      ∀ Y : ModuleFlag (★ℂ) ν.J,
      NearFlags (K := ★ℂ) (sharp S.k (d + 3)) (push g.val (data.flag () h.s)) Y →
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague S.k β ε)
        (push g.val (quiescent (ν.Y.H p))) Y := by
  eventually M =>
  intro _ _ _ S u i _ X p measured r t l β h b d o data ν g spin Y active
  have := o.giant
  have := o.giant'
  have sub : BoundLE (Poly S.k) (Subpower (swell S.k β)) := o.jump.lift
  have : MulTo (vague S.k β 1) (Poly S.k) (vague S.k β 1) := sub.mul_right
  have cost : Holds (vague S.k β 1) h.s := by
    have c0 : Cost (swell S.k β) (-1) (S.rs β) := by
      rw [Scale.rs, RealAPI.exp_neg]
      exact Transport.Scale.Good.inv_price o.meter.gap.upper
    exact c0.of_le h.radius.le
  have wet := ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans
    sub.mist) (ComplexAPI.cnorm_nonneg _) cost
  have variation : NearFlags (K := ★ℂ) (vague S.k β 1) (data.flag () h.s) (data.flag () 0) :=
    ((t.first).view_near wet cost).tens ((t.second).view_near wet cost).dual
      (BoundLE.nonpos (by norm_num))
  refine dormant_from_centre o spin one_pos ?_ variation active
  have read := (‡displaced_pair_casts r.cert t.y).2
  change NearFlags _ (quiescent t.grading) ((t.first.F 0).tensor (dualF (t.second.F 0)))
  rw [LandingChart.grading, read, t.first_pin l _ (wet_zero _), t.second_pin l _ (wet_zero _),
    ‡EstimateFamily.visit_zero, ‡EstimateFamily.visit_zero, t.landing]
  exact NearFlags.refl _

/-- A paired leaf at a single selected lift, with the same sector and turn
in the note and in the measured comparison. -/
theorem WindowChart.selected_at (q : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : WindowChart r p L) (l : L)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      Limited S.C → 2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      r.cost + r.cost ≤ q → ∀ (w : β ∈ Set.Icc S.b₀ S.b₁),
      t.data.SelectedNote (fun _ => p) d q () l w h := by
  eventually M =>
  intro _ _ _ S u i _ X p measured r t l β h b d o limited depth large w
  have := o.giant
  obtain ⟨reg, polar, _, move, active⟩ :=
    ‡(LandingChart.active (H := H) (j := j) (W := W) (V := V) (L := L)) t.lift t.chart l h o depth
  have cost := ‡(LandingChart.small_price (H := H) (j := j) (W := W) (V := V) (L := L))
    t.lift t.chart l h t.small
  refine (LeafData.selectedNote_iff _ _ _ _ _ _ _ _).mpr
    ⟨reg, ⟨polar, cost.trans (Nat.cast_le.mpr large), move, rfl⟩, active, ?_⟩
  have pos : 0 ≤ S.C := le_trans (by positivity) depth
  have sector := ‡Displaced.sector_poly o.giant.huge limited pos h
  have spin := ‡arrival_spin t.lift.cert p h.sector sector
  exact ‡(LandingChart.quiet (H := H) (j := j) (W := W) (V := V) (L := L)) t.lift t.chart l h o
    (spin.tens spin.dual) _ active

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
