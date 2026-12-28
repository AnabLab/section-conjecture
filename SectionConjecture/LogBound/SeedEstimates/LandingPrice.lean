import SectionConjecture.LogBound.SeedEstimates.WindowChart
import SectionConjecture.LogBound.SeedEstimates.LandingChart
import SectionConjecture.LogBound.SeedEstimates.LandingCosts

/-!
# Pairing costs on a widened landing chart

Only the length of the original pairing enters the height and grading bounds.
The estimate for the enlarged region may use a larger certificate.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe v
variable [Tangent.Current] {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {L : Type v}

/-- Both notes carry the pairing of the original variation, independently of the phase. -/
theorem LandingChart.small_price :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : LandingChart r p L) (l : L)
      {β : ★ℝ} (h : S.Phase β) {d : ℕ} (_small : ☆(X.V.pairing.L ≤ ⬡((d : ★ℕ)))),
      Scale.pairHeight (t.data.note () l h) ≤ (d + d : ℕ) := by
  eventually M =>
  intro _ _ _ S _ u i _ X p measured r t l β h d small
  rw [Nat.cast_add]
  change Scale.pairHeight (Displaced.pairSeed (i := i.E)
    ☆(X.note ⬡(t.step l) ⬡(t.a l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))
    ☆(X.note ⬡(t.step l) ⬡(t.b l) ⬡(h.s) ⬡(h.sector) ⬡(h.turn))) ≤ (d : ★ℕ) + (d : ★ℕ)
  unfold Scale.pairHeight Displaced.pairSeed Displaced.tensSeed Displaced.dualSeed
  transfer +merge [small]
  exact Nat.add_le_add small small

local instance : HodgeMetric.Rules := HodgeMetric.rules

/-- Use the certificate for period variation and the original bound for its fibre. -/
theorem LandingChart.small_casts :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : LandingChart r p L)
      {d : ℕ} (_small : ☆(X.V.pairing.L ≤ ⬡((d : ★ℕ)))),
      Casts t.grading (d + d) := by
  eventually M =>
  intro _ _ _ S _ u i _ X p measured r t d small
  have good := r.cert.good
  obtain ⟨cast, _⟩ := ‡casts_mhs i.E (X.fiber t.y) d (by
    transfer [good, small]
    exact (X.c.fiber_fits good.periodVariation _).mono small)
  exact cast.tensor cast.dual

/-- Use the enlarged certificate only for the analytic bound. -/
theorem WindowChart.costs :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {p : S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : WindowChart r p L) (_l : L)
      {m : ℕ}, r.cost + r.cost ≤ m →
      Casts t.grading m ∧ Both (Poly S.k) t.grading := by
  eventually M =>
  intro _ _ _ S _ u i _ X p measured r t l m le
  have big := ‡(LandingChart.costs (H := H) (j := j) (W := W) (V := V) (L := L))
    t.lift t.chart l le_rfl
  have cast := ‡(LandingChart.small_casts (H := H) (j := j) (W := W) (V := V) (L := L))
    t.lift t.chart t.small
  exact ⟨cast.mono le, big.2⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
