import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Availability.LowPrecision
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-!
# The gauge at a displaced landing

The sharp estimate on one window uses a single weight basis. Its scaled
columns at a fixed time therefore compare both metric gauges with one frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport HodgeMetric
open scoped LaurentSeries Matrix.Norms.Elementwise

variable [Tangent.Current]

private theorem common_gauge {J : Type} [DecidableEq J] [Fintype J]
    {X : HodgeEstimate J} {b : ℕ} (sharp : X.Sharp b)
    {y z : X.B.D.Mark} (hy : y ∈ X.S) (hz : z ∈ X.S)
    {u t : ℝ} (hu : 1 ≤ u) (ay : X.bulkAt y ≤ Real.exp u) (az : X.bulkAt z ≤ Real.exp u)
    (le : b * u ≤ t) :
    ∃ G : GL J ℝ, HodgeMetric.both ((X.gaugeAt y t)⁻¹ * G) ≤ (2 * u)^b ∧
      HodgeMetric.both ((X.gaugeAt z t)⁻¹ * G) ≤ (2 * u)^b := by
  obtain ⟨_, _, R, _, _, est⟩ := sharp
  obtain ⟨A, ea, a⟩ := est y hy u t hu ay le
  obtain ⟨D, ed, d⟩ := est z hz u t hu az le
  have e : A = D := Units.ext (ea.trans ed.symm)
  subst D
  exact ⟨_, a, d⟩

/-- The weight basis and the diagonal at time Ck are common to the two marks.
Subpower depth pays for changing either gauge to those same columns. -/
theorem pairedGauge_close :
    ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k],
      1 ≤ S.C → X.Sharp → ∀ (y z : X.Mark) (u : ★ℝ),
        ☆(y ∈ X.S) → ☆(z ∈ X.S) → 1 ≤ u →
        X.bulk y ≤ sExp u → X.bulk z ≤ sExp u → S.dust u →
        GaugeClose S.dust (pairedGauge X S y) (pairedGauge X S z) := by
  eventually M =>
  rintro i _ X S hk one ⟨_, ⟨b, rfl⟩, sharp⟩ y z u hy hz hu ay az small
  have non := zero_le_one.trans hu
  have le := le_mul_of_one_le_left hk.huge.nonneg one
  have bound := (((Subpower.natCast hk.huge b).mul' small non hk.huge).lt hk.huge).le.trans le
  have cost := ((Subpower.ofNat hk.huge 2).mul' small non hk.huge).pow (by positivity) b hk.huge
  obtain ⟨G, gy, gz⟩ : ∃ G : iGL ℝ i.E,
      ☆(HodgeMetric.both ((X.gaugeAt y ⬡(S.C * S.k))⁻¹ * G)) ≤ (2 * u)^b ∧
      ☆(HodgeMetric.both ((X.gaugeAt z ⬡(S.C * S.k))⁻¹ * G)) ≤ (2 * u)^b := by
    transfer [sharp, hy, hz, hu, ay, az, bound]
    apply common_gauge sharp hy hz hu ay az
    simpa using bound
  have compare (v : X.Mark)
      (g : ☆(HodgeMetric.both ((X.gaugeAt v ⬡(S.C * S.k))⁻¹ * G)) ≤ (2 * u)^b) :
      GaugeClose S.dust (asGL ℝ i.E ✧(X.gaugeAt v ⬡(S.C * S.k))) (asGL ℝ i.E G) := by
    unfold GaugeClose
    lin_simp
    apply ‡(asGL_bound ℝ) ‡readsReal cost
    transfer [g]
    exact g
  have same : GaugeClose S.dust (asGL ℝ i.E ✧(X.gaugeAt y ⬡(S.C * S.k)))
      (asGL ℝ i.E ✧(X.gaugeAt z ⬡(S.C * S.k))) :=
    (compare y gy).trans (compare z gz).symm
  exact same.tens same.dual

/-- A low reference and any second landing of subpower depth suffice.
The membership and bulk bounds survive regauging of the algebraic frame. -/
theorem pairedGauge_of_low :
    ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k],
      1 ≤ S.C → X.Sharp → ∀ (y z : X.Mark) (v : ★ℝ),
        ☆(y ∈ X.S) → X.ReturnEstimates S y →
        ☆(z ∈ X.S) → 1 ≤ v → X.bulk z ≤ sExp v → S.dust v →
        GaugeClose S.dust (pairedGauge X S y) (pairedGauge X S z) := by
  eventually M =>
  intro i _ X S hk one sharp y z v hy h hz hv az small
  obtain ⟨d, hd, ay, sd⟩ : ∃ d, v ≤ d ∧ X.bulk y ≤ sExp d ∧ S.dust d := by
    refine ⟨_, le_max_right .., ?_, h.max small⟩
    transfer
    have t := bulk_pos X.B y
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2))
      ((Real.log_le_iff_le_exp (by unfold HodgeEstimate.bulkAt; positivity)).mp (le_max_left ..))
  exact ‡pairedGauge_close (S := S) one sharp y z d hy hz (hv.trans hd) ay
    (az.trans (RealAPI.exp_le_exp.mpr hd)) sd

variable {R P : Type} [CommRing R] {n : FI} {H : HodgeEstimate n}
  {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}

/-- A measured reference pick and a ready displaced step supply the gauge
comparison without any further identification of the two landings. -/
theorem PairLift.gauge_at :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (p : S.Pick) (q : X.Step) (v : ★ℝ),
      1 ≤ S.C → p ∈ measured → Limited v → ☆(X.Ready q.y v) →
      GaugeClose S.dust (X.duo S r.pick p) (pairedGauge X S (X.landing q)) := by
  eventually M =>
  intro _ _ _ S hk u i _ X measured r p q v one hp hv ready
  have h := r.low p hp
  have hy : ☆(⬡(X.landing (r.pick p)) ∈ X.S) := by
    have a := (r.cert.admits p).mem
    transfer [a]
    exact a
  have hz : ☆(⬡(X.landing q) ∈ X.S) := by
    transfer [ready]
    exact ready.mem
  have hv1 : 1 ≤ v := by transfer [ready]; exact ready.one_le
  have hqv : X.bulk (X.landing q) ≤ sExp v := by transfer [ready]; exact ready.bulk
  exact ‡pairedGauge_of_low (S := S) one r.sharp (X.landing (r.pick p)) (X.landing q)
    v hy h hz hv1 hqv (hv.subpower hk.huge)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
