import SectionConjecture.LogBound.SeedEstimates.ArrivalReceipt

/-!
# The displaced surface in the frame at turn zero

At a return with trivial marked transport, the absolute move on the sample
is the relative move between turns of the reference shot. Both occurrences
of the reference transport cancel before we pair the two arms.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open Transport.Scale

/-- The comparison on a tensor with the dual of another family.
For a paired leaf use the same family twice, and take the last turn to be zero. -/
theorem across_tensor_dual {R : Availability.Diagram}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (X : ComparisonFamily R I) (Y : ComparisonFamily R J) (c : R.Pick) (u v : R.Turn) :
    (X.tensor Y.dual).across c u c v =
      glTens (X.across c u c v, glDual (Y.across c u c v)) := by
  have e : Y.dual.across c u c v = glDual (Y.across c u c v) := by
    simp only [ComparisonFamily.across, ComparisonFamily.dual, map_inv, _root_.map_mul]
  rw [← e]
  change glTens (X.move c u, Y.dual.move c u) * (glTens (X.move c v, Y.dual.move c v))⁻¹ = _
  rw [← map_inv, ← _root_.map_mul]
  rfl

/-- The pair at the chosen lift, expressed on the reference wires. -/
theorem arrival_pair_across [M : World] [Arith M] [AutWorld M] [TwoAdic M]
    {S : Transport.Scale} {I : Type} [DecidableEq I] [Fintype I]
    (X : ComparisonFamily S.diagram I) (c : S.Pick) {β : ★ℝ} (h : S.Phase β) :
    (X.tensor X.dual).across c h.turn c 0 =
      glTens (X.across c h.turn c 0, glDual (X.across c h.turn c 0)) :=
  across_tensor_dual X X c h.turn 0

variable [Tangent.Current]

/-- The nilpotent logarithm of the shot is independent of the chosen return. -/
private theorem shot_reset {I : Type} [DecidableEq I] [Fintype I] (X : HodgeEstimate I)
    (p q : EmbeddingReturn X.B.D) (n : ℤ) (t : (X.shot p).tr = 1) :
    (X.shot q).move n * ((X.shot q).move 0)⁻¹ = (X.shot p).move n := by
  have z : (X.shot q).move 0 = (X.shot q).tr := by
    simp [PointComparison.move, PointComparison.flow]
  rw [z, PointComparison.move, mul_inv_cancel_right, PointComparison.move, t, _root_.mul_one]
  rfl

/-- Keep the gauge at the displaced point and reset the move at the reference pick. -/
theorem arrival_surface_across :
    ∀ᵂ M, ∀ [AutWorld M] [BandRules M] {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] {d x j},
    X.Cert S d x j → ∀ (c : S.Pick) (p : X.Step) (a : X.Slope)
      {β : ★ℝ} (h : S.Phase β) (N : Scale.Sm i),
    ☆(X.PhaseEstimate p a ⬡(S.C * S.k) ⬡(h.s) ⬡(h.sector) ⬡(h.turn) N) →
    ☆((X.shot p).tr = 1) →
    S.Surface (i := i.E) N X.tone d
      (asGL ℝ i.E ✧(X.gaugeAt ⬡(X.landing p) ⬡(S.C * S.k)))
      ((X.snap S j).across c h.turn c 0) (Scale.sailFlag N) := by
  eventually M =>
  intro _ _ i _ X S hk d x j cert c p a β h N r t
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
  · have shot := ‡EstimateFamily.shotEq X S j c
    rw [ComparisonFamily.across, shot.move, shot.move]
    rw [‡(asGL_inv ℚ_[2]), ‡(asGL_mul ℚ_[2])]
    apply congrArg (asGL ℚ_[2] i.E)
    transfer [r, t]
    rw [← r.move]
    exact shot_reset _ _ _ _ t

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
