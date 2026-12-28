import SectionConjecture.LogBound.SeedEstimates.MovingFramesAt
import SectionConjecture.LogBound.SeedEstimates.BeforeRebaseTargetRanks

/-!
# Simultaneous bases from the tests fixed at the original origin

Only the target intersection ranks, the forgotten kernel ranks and the
continuous root frames enter compactness. None of these tests needs a
new open once the translated display has been chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide MarkedWires Matrix Module
open PeriodFlags (jetCut jetTest jetTest_ker)
open FlagInterpolation (push push_mul push_one)

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)

namespace DisplayColumns

set_option maxHeartbeats 400000 in
theorem moving_bounds_at {x : D.1.A} (roots : s.MovingFramesAt x)
    (target : p.TargetRanksAt x)
    {W : Set D.1.Mark} (hw : W.Nonempty) (hc : IsCompact W)
    (reg : ∀ z ∈ W, D.1.eval z x ≠ 0)
    (w : (a.cold.live.table π onto).Window a.cold.live.plan) (hwW : w.W = {z | z.y ∈ W})
    (hb : w.b = 1)
    (kernel : ∀ v ∈ w.W, ∀ z ∈ w.W, Bare.Window.KernelRanks (a.side b forgotten poly) w w v z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : EmbeddingReturn D.1) {I X O : FI}
      (Q : BlockBases (Restriction.systems a.W h d R I X O)),
      w.Lands v Q.moving.tape Q.dormantMoving.tape →
        (a.side b forgotten poly).MovingSimultaneous Q.moving C ∧
        (a.side b forgotten poly).MovingSimultaneous Q.dormantMoving C := by
  let y := fun z : EmbeddingReturn D.1 => z.y
  let : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨L, M, dL, dM, cL, cM, eq⟩ := a.cold.moving_frames roots W hw hc reg
  obtain ⟨comp, _⟩ := compact_landings (E := D.1) ind hc
  rw [← hwW] at comp cL cM
  have land (z) (hz : z ∈ w.W) : w.Lands z (L z).tape (M z).tape := by
    have hy : z.y ∈ W := by rw [hwW] at hz; exact hz
    refine ⟨hz, ?_, ?_⟩
    · rw [hb, Units.val_one, one_mul]
      exact (eq z hy).1
    · rw [hb, Units.val_one, push_one]
      exact (eq z hy).2
  have test (z) (hz : z ∈ w.W) : D.1.eval z.y x ≠ 0 :=
    reg z.y (by rw [hwW] at hz; exact hz)
  have compare (v) (hv : v ∈ w.W) (u) (hu : u ∈ w.W) (r q : ℤ) (lo : 1 ≤ q) (hi : q ≤ 4) :
      (a.side b forgotten poly).movingIntersection (L v) r q =
        (a.side b forgotten poly).movingIntersection (L u) r q ∧
      (a.side b forgotten poly).movingIntersection (M v) r q =
        (a.side b forgotten poly).movingIntersection (M u) r q := by
    have ker := kernel v hv u hu
    have lv := land v hv
    have lu := land u hu
    have hr := target v u (test v hv) (test u hu)
    obtain ⟨l, m⟩ := a.target_lands b π onto w v (L v) (M v) hb lv
    obtain ⟨l', m'⟩ := a.target_lands b π onto w u (L u) (M u) hb lu
    have hkL (j : ℤ) : finrank ℂ ((a.side b forgotten poly).forgottenTape (L v) j) =
        finrank ℂ ((a.side b forgotten poly).forgottenTape (L u) j) := by
      change (a.side b forgotten poly).kernelRank (L v).tape j =
        (a.side b forgotten poly).kernelRank (L u).tape j
      rw [lv.active, lu.active]
      exact ker.active j
    have hkM (j : ℤ) : finrank ℂ ((a.side b forgotten poly).forgottenTape (M v) j) =
        finrank ℂ ((a.side b forgotten poly).forgottenTape (M u) j) := by
      change (a.side b forgotten poly).kernelRank (M v).tape j =
        (a.side b forgotten poly).kernelRank (M u).tape j
      rw [lv.dormant, lu.dormant]
      exact ker.dormant j
    exact ⟨(a.side b forgotten poly).movingIntersection_target_eq (L v) (L u)
      (push (Y.P v.y).val (p.evaluate (D.1.eval v.y)))
      (push (Y.P u.y).val (p.evaluate (D.1.eval u.y))) l l' hkL
      (fun mode j => (hr mode j).1) r q lo hi,
      (a.side b forgotten poly).movingIntersection_target_eq (M v) (M u)
      (quiescent (v.shot Y).H) (quiescent (u.shot Y).H) m m' hkM
      (fun mode j => (hr mode j).2) r q lo hi⟩
  obtain ⟨U, hU, left⟩ :=
    (a.side b forgotten poly).compact_movingSimultaneous_of_degrees L w.W comp cL
      (fun v _ z _ => dL z v)
      (fun v hv z hz i q lo hi => (compare v hv z hz ((L v).degree i) q lo hi).1)
  obtain ⟨V, _, right⟩ :=
    (a.side b forgotten poly).compact_movingSimultaneous_of_degrees M w.W comp cM
      (fun v _ z _ => dM z v)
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
