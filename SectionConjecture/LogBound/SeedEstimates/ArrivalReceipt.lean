import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf
import OAI.AlgebraicGeometry.ZilberPink.Availability.PairedSymbols

/-!
# A receipt at the displaced return

The price of the fixed packet and the depth of the displaced return
are limited. Both radii therefore lie inside the same chart. The move
in the receipt uses the actual turn of the issued phase.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

variable [Tangent.Current]

/-- The very same sample has the phase estimate and regularity. The
direction can be internal, as can the centre at which it is lifted. -/
theorem arrival_receipt :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {S : Transport.Scale} {d x j}, X.Cert S d x j →
      ∀ (p : X.Step) (a : X.Slope) {β : ★ℝ} (h : S.Phase β) {u : ★ℝ},
      Huge (S.k ^ β) → Huge (S.C * S.k) → Limited u → ☆(X.Ready p.y u) →
      ☆(‖a‖ ≤ Real.exp u) → ☆(∃ b, p.φ ∘ b = a) →
      let N := ☆(X.note p a ⬡(h.s) ⬡(h.sector) ⬡(h.turn))
      ☆(X.PhaseEstimate p a ⬡(S.C * S.k) ⬡(h.s) ⬡(h.sector) ⬡(h.turn) N) ∧
      ☆N.Regular := by
  eventually M =>
  intro _ _ i _ X S d x j cert p a β h u hs ht hu ready size hit N
  obtain ⟨n, hn⟩ := (‡EstimateFamily.Cert.price cert).mul hu
  have small : cnorm h.s < sExp (-(X.price * u)) := by
    rw [h.radius, Scale.rs, RealAPI.exp_lt_exp, neg_lt_neg_iff]
    exact (le_abs_self _).trans_lt (hn.trans_lt (hs n))
  have large : X.price * u ≤ S.C * S.k :=
    (le_abs_self _).trans (hn.trans (ht n).le)
  have e : ☆(⬡(h.sector) + (⬡(h.turn) : ℂ)) = h.τ := by
    transfer
    simp
  have q : ☆(Puiseux.q (⬡(h.sector))) = h.w := by
    generalize h.sector = z at *
    transfer [e]
    rw [← e, Puiseux.q_add, Tangent.q_int, mul_one]
  have rad : ☆(‖Puiseux.q ⬡(h.sector)‖ = Real.exp (-⬡(S.C * S.k))) := by
    transfer [q, h.radius_q]
    rwa [q]
  have angle : ☆(|(⬡(h.sector)).re| ≤ 1) := by
    transfer
    rw [Complex.sub_re, Complex.intCast_re, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have good := cert.good
  dsimp only [N]
  transfer [good, ready, size, hit, small, large, rad, angle]
  obtain ⟨b, hb⟩ := hit
  exact ⟨Displaced.receipt good ready size small large rad angle _,
    Displaced.note_regular good ready size small large rad angle _ hb⟩

open Transport.Scale

/-- The degree and price come from the certificate. Only the actual arrival needs
the phase estimate, and transport to the reference is required only on the binary side. -/
theorem arrival_surface :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] {d x j},
    X.Cert S d x j → ∀ (c : S.Pick) (p : X.Step) (a : X.Slope)
      {β : ★ℝ} (h : S.Phase β) (N : Scale.Sm i),
    ☆(X.PhaseEstimate p a ⬡(S.C * S.k) ⬡(h.s) ⬡(h.sector) ⬡(h.turn) N) →
    ☆((X.shot p).tr = (X.shot ⬡(j c)).tr) →
    S.Surface (i := i.E) N X.tone d
      (asGL ℝ i.E ✧(X.gaugeAt ⬡(X.landing p) ⬡(S.C * S.k)))
      ((X.snap S j).move c h.turn) (Scale.sailFlag N) := by
  eventually M =>
  intro _ _ i _ X S hk d x j cert c p a β h N r tr
  have price := ‡EstimateFamily.Cert.price cert
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · transfer [r]
    exact r.anti
  · apply ‡(asGL_bound ℂ) readsComplex price
    transfer [r]
    exact r.polar
  · obtain ⟨g, frame, bound⟩ : ∃ g : iGL ℂ i.E, carriesFrame N g ∧
        ☆(HodgeMetric.both ((GeneralLinearGroup.map (algebraMap ℝ ℂ)
          (X.gaugeAt p.y ⬡(S.C * S.k)))⁻¹ * g)) ≤ X.price := by
      transfer [r]
      exact r.frame
    refine ⟨g, frame, ?_⟩
    unfold GaugeClose cxGL cxMap
    lin_simp
    apply ‡(asGL_bound ℂ) readsComplex (price.subpower hk.huge)
    transfer [bound]
    exact bound
  · have good := cert.good
    transfer [r, good]
    exact r.bound.trans_le good.L_le
  · rw [(‡EstimateFamily.shotEq X S j c).move]
    apply congrArg (asGL ℚ_[2] i.E)
    transfer [r, tr]
    rw [← r.move]
    unfold PointComparison.move
    rw [tr]
    rfl

open scoped Matrix.Norms.Elementwise

/-- Compare the actual smooth note to the flag spun at the reference pick.
No comparison of the two return periods is required. -/
theorem arrival_blur : ∀ᵂ M, ∀ [AutWorld M] [BandRules M] {i : Ix} [Finite i.E]
    {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] (d : ℕ) (j : S.Pick → X.Step)
    (c : S.Pick) (p : X.Step) (a : X.Slope) {β : ★ℝ} (h : S.Phase β) (N : Scale.Sm i),
    ☆(X.PhaseEstimate p a ⬡(S.C*S.k) ⬡(h.s) ⬡(h.sector) ⬡(h.turn) N) →
    2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
    NearFlags (K := ★ℂ) (sharp S.k (d + 3)) (push ((X.snap S j).spin c h.sector).val
      (X.flag (X.visit (X.landing p) a h.s))) (Scale.sailFlag N) := by
  eventually M =>
  intro _ _ i _ X S hk d j c p a β h N est depth
  have hu : Huge (sExp S.k) := hk.huge.exp
  have : Giant (sExp S.k) := ⟨hu⟩
  obtain ⟨g, b, e⟩ : ∃ g : iGL ℂ i.E, ☆‖g.val - 1‖ ≤ sExp (-(S.C * S.k) / 2) ∧
      ☆(N.F = push g.val (push ((X.shot ⬡(j c)).spin ⬡(h.sector)).val
        (X.hodge ⬡(X.visit (X.landing p) a h.s)))) := by
    transfer [est]
    exact est.blur
  refine ⟨asGL ℂ i.E g, ?_, ?_⟩
  · apply Pert.of_mist _ (BoundLE.drop hu (neg_neg_of_pos (by positivity) :
      -((d + 3 : ℕ) : ℝ) < 0))
    lin_simp
    apply ‡(asMat_bound ℂ) readsComplex (Displaced.sharp_cusp hk.huge.pos.le depth)
    transfer [b]
    exact b
  · rw [(‡EstimateFamily.shotEq X S j c).spin]
    funext k
    unfold EstimateFamily.flag Scale.sailFlag
    lin_transfer [e]
    exact fun q => congrFun q.symm _

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
