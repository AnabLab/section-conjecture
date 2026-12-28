import SectionConjecture.LogBound.SeedEstimates.LandingOccurrence
import SectionConjecture.LogBound.SeedEstimates.WalkLeg
import SectionConjecture.LogBound.SeedEstimates.Rechart
import SectionConjecture.LogBound.SeedEstimates.WindowChart
import SectionConjecture.LogBound.SeedEstimates.GradingProduct

/-!
# The prescribed compact window over one reference lift

The reference and the displaced chart have the same formal transports,
gauge and comparison family. The whole sample is unchanged by enlarging
the region of the analytic estimate.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open HodgeBounds HodgeBounds.FourierGates HodgeMetric

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace PairRequest

variable (q : PairRequest B E)

/-- Start from the reference on the original gauge open. The chart
uses the given landing, without choosing a sector representative. -/
theorem on_compact (W : Set E.1.Mark) (hW : IsCompact W) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} [Finite (Ix.E ☆q.n)] {X : EstimateFamily ☆q.n}
      (r : PairLift u measured X q.Y q.mark q.active q.idle) (π : S.Pick), π ∈ measured →
      ☆(X = q.Y) → ∀ p : ★(EmbeddingReturn E.1), ☆(p.y ∈ W) →
        ∃ t : WindowChart r π Unit,
          ☆((M5.ReturnSlot.mk ⬡(☆q.n) ⬡(t.family) ⬡(t.step ()) ⬡(t.a ()) ⬡(t.b ())).read =
            (q.slotAt (atLanding p)).read) ∧
          GradingAt (m := q.n) (fun y => q.Y.shot (q.mark y)) p (t.family.fork t.chart.y) ∧
          ∀ z, InSmallDisc (Poly S.k) z →
            WalkAt (n := q.frame) q.walkFlag p z (t.data.flag () z) := by
  obtain ⟨k, m, good, sharp, v, _, bounds⟩ := q.compact_enlarged W hW
  have atMark := q.chart_at W good bounds
  have issue := Rechart.issue q.Y (q.windowMarks W) k m good sharp
  eventually M =>
  intro _ _ _ S _ u measured _ X r π paid same p hp
  obtain ⟨Y, eq, ext, hg, hs⟩ := ‡issue X same
  obtain ⟨s, _, _, ha, hb, snap, duo, _⟩ :=
    ‡(Rechart.lift (H := q.Y) (j := q.mark) (W := q.active) (V := q.idle))
      (Y := Y) r m (by transfer +merge [ext]; exact ext) (by transfer +merge [hg]; exact hg) hs
  obtain ⟨t, read, land, first, second⟩ := ‡atMark s π paid eq p hp
  have small : ☆(Y.V.pairing.L ≤ ⬡((r.cost : ★ℕ))) := by
    have h := r.cert.good
    transfer +merge [ext, h]
    obtain ⟨_, _, rfl⟩ := ext
    exact h.L_le
  obtain ⟨b, hb₀⟩ : ∃ b : internalDiagram (Ix.E ☆q.n),
      ☆((⟨⬡(ixOf (Ix.E ☆q.n)), ⬡b⟩ : Σ n : FI, PointComparison n) =
        ⟨q.n, q.Y.shot (q.mark p)⟩) := by
    transfer
    exact ⟨_, rfl⟩
  refine ⟨⟨Y, s, t, ha, hb, snap, duo, by transfer +merge [small]; exact small⟩,
    ?_, ⟨b, ?_, ?_⟩, ?_⟩
  · transfer +merge [read]
    exact read
  · transfer +merge [hb₀]
    exact hb₀
  · change Y.fork t.y = _
    apply congrArg (asGL ℂ _)
    transfer +merge [eq, hb₀, land]
    subst Y
    cases hb₀
    rw [eq_of_heq land]
    rfl
  · intro z wet
    have h := t.first_pin () z wet
    have j := t.second_pin () z wet
    rw [t.landing] at h j
    exact ‡(q.walk_both (q.Y.S ∪ q.windowMarks W) k) (y := t.y) (a := t.a ()) (b := t.b ())
      t.first t.second (by transfer +merge [eq]; exact eq) land first second wet h j

end PairRequest
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
