import SectionConjecture.LogBound.SeedEstimates.ActiveRoot
import SectionConjecture.LogBound.SeedEstimates.DormantRoot
import SectionConjecture.LogBound.SeedEstimates.DisplaySliceRanks

/-!
# Uniform moving bounds at every landing in a compact window

The regularity and rank tests are chosen before the compact set of marks.
Pull the compact set back to the returns in the topology induced by
the landing. The continuous frames there and the nominated blocks
have the same tapes, so the same simultaneous bases work for both.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide MarkedWires Matrix
open FlagInterpolation (push_one)

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ D : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)

namespace DisplayColumns

set_option maxHeartbeats 400000 in
/-- Both bounds are uniform in the return, the scalar index sets and the
nominated bases. Only invariance of the preliminary cuts under the target
period is required. For the tilted jet use PeriodFlags.tilt_period_jetCut. -/
theorem geometric_movingBounds
    (stable : ∀ m z, ∀ x ∈ PeriodFlags.jetCut h d R m,
      (Y.P z).val *ᵥ x ∈ PeriodFlags.jetCut h d R m) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∀ W : Set D.1.Mark, W.Nonempty → IsCompact W →
      (∀ t ∈ W, D.1.eval t x ≠ 0) →
      ∀ w : (a.cold.live.table π onto).Window a.cold.live.plan, w.W = {z | z.y ∈ W} → w.b = 1 →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : EmbeddingReturn D.1) {I X O : FI}
        (Q : BlockBases (Restriction.systems a.W h d R I X O)),
        w.Lands v Q.moving.tape Q.dormantMoving.tape →
          (a.side b forgotten poly).MovingSimultaneous Q.moving C ∧
          (a.side b forgotten poly).MovingSimultaneous Q.dormantMoving C := by
  let y := fun z : EmbeddingReturn D.1 => z.y
  let : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨x, hx, _, active⟩ := a.cold.live.active_root (B := B) ind
  obtain ⟨t, ht, _, dormant⟩ := a.cold.live.dormant_root (B := B) ind
  obtain ⟨e, he, ranks⟩ := a.slice_ranks_open b forgotten poly π onto s.returnCharts stable
  refine ⟨x * t * e, mul_ne_zero (mul_ne_zero hx ht) he, ?_⟩
  intro W hw hc reg w hwW hb
  have good (z) (hz : z ∈ W) :
      (D.1.eval z x ≠ 0 ∧ D.1.eval z t ≠ 0) ∧ D.1.eval z e ≠ 0 := by
    simpa only [_root_.map_mul, mul_ne_zero_iff] using reg z hz
  obtain ⟨L, dL, cL, eL⟩ := active W hw hc (fun z hz => (good z hz).1.1)
  obtain ⟨M, dM, cM, eM⟩ := dormant W hw hc (fun z hz => (good z hz).1.2)
  obtain ⟨comp, _⟩ := compact_landings (E := D.1) ind hc
  rw [← hwW] at comp cL cM
  have land (z) (hz : z ∈ w.W) : w.Lands z (L z).tape (M z).tape := by
    have hy : z.y ∈ W := by rw [hwW] at hz; exact hz
    refine ⟨hz, ?_, ?_⟩
    · rw [hb, Units.val_one, one_mul]
      exact eL z hy
    · rw [hb, Units.val_one, push_one]
      exact eM z hy
  have test (z) (hz : z ∈ w.W) : D.1.eval z.y e ≠ 0 :=
    (good z.y (by rw [hwW] at hz; exact hz)).2
  have compare (v) (hv : v ∈ w.W) (z) (hz : z ∈ w.W) :=
    ranks w hb v z (test v hv) (test z hz) (L v) (M v) (L z) (M z) (land v hv) (land z hz)
  obtain ⟨U, hU, left⟩ :=
    (a.side b forgotten poly).compact_movingSimultaneous_of_degrees L w.W comp cL
      (fun v _ z _ => (dL z).trans (dL v).symm)
      (fun v hv z hz i q lo hi => (compare v hv z hz ((L v).degree i) q lo hi).1)
  obtain ⟨V, _, right⟩ :=
    (a.side b forgotten poly).compact_movingSimultaneous_of_degrees M w.W comp cM
      (fun v _ z _ => (dM z).trans (dM v).symm)
      (fun v hv z hz i q lo hi => (compare v hv z hz ((M v).degree i) q lo hi).2)
  refine ⟨max U V, hU.trans (le_max_left _ _), ?_⟩
  intro v I X O Q hQ
  have hland := land v hQ.inside
  obtain ⟨P₁, hp, ap, bp⟩ := (left v hQ.inside).mono (le_max_left U V)
  obtain ⟨P₂, hq, aq, bq⟩ := (right v hQ.inside).mono (le_max_right U V)
  exact ⟨⟨P₁, hp.trans (hland.active.trans hQ.active.symm), ap, bp⟩,
    ⟨P₂, hq.trans (hland.dormant.trans hQ.dormant.symm), aq, bq⟩⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
