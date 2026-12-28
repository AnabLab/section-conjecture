import SectionConjecture.LogBound.SeedEstimates.ActiveRoot
import SectionConjecture.LogBound.SeedEstimates.DormantRoot
import SectionConjecture.LogBound.SeedEstimates.WindowMovingRanks

/-!
# Uniform moving bounds at every landing in a compact window

The two regularity tests are chosen before the compact set of marks.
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

local notation "side₀" => DisplayColumns.side a b forgotten poly
local notation "Win" => Bare.Window (a.cold.live.table π onto) a.cold.live.plan

set_option maxHeartbeats 400000 in
/-- Both bounds are uniform in the return, the scalar index sets and the
nominated bases. The extensions witnessing the readings may vary with the mark. -/
theorem window_movingBounds :
    ∃ x : D.1.A, x ≠ 0 ∧ ∀ W : Set D.1.Mark, W.Nonempty → IsCompact W →
      (∀ t ∈ W, D.1.eval t x ≠ 0) →
      ∀ w : Win, w.W = {z | z.y ∈ W} → w.b = 1 →
      ∀ {J : Ranks.Hodge h d R} {S : MarkedWires.Shape},
      (∀ z ∈ w.W, ∃ (A : HodgeData S J) (u : Bool) (l : Location A u)
        (E : Extension l), p.ReadsAt z E) →
      (∀ v ∈ w.W, ∀ z ∈ w.W, Bare.Window.KernelRanks side₀ w w v z) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : EmbeddingReturn D.1) {I X O : FI}
        (Q : BlockBases (JointPlan.Centres.Restriction.systems a.W h d R I X O)),
        w.Lands v Q.moving.tape Q.dormantMoving.tape →
          (side₀).MovingSimultaneous Q.moving C ∧
          (side₀).MovingSimultaneous Q.dormantMoving C := by
  let y := fun z : EmbeddingReturn D.1 => z.y
  let : TopologicalSpace (EmbeddingReturn D.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨x, hx, _, active⟩ := a.cold.live.active_root (B := B) ind
  obtain ⟨t, ht, _, dormant⟩ := a.cold.live.dormant_root (B := B) ind
  refine ⟨x * t, mul_ne_zero hx ht, ?_⟩
  intro W hw hc reg w hwW hb J S read ranks
  have both (z) (hz : z ∈ W) : D.1.eval z x ≠ 0 ∧ D.1.eval z t ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using reg z hz
  obtain ⟨L, dL, cL, eL⟩ := active W hw hc (fun z hz => (both z hz).1)
  obtain ⟨M, dM, cM, eM⟩ := dormant W hw hc (fun z hz => (both z hz).2)
  obtain ⟨comp, _⟩ := compact_landings (E := D.1) ind hc
  rw [← hwW] at comp cL cM
  have land (z) (hz : z ∈ w.W) : w.Lands z (L z).tape (M z).tape := by
    have hy : z.y ∈ W := by rw [hwW] at hz; exact hz
    refine ⟨hz, ?_, ?_⟩
    · rw [hb, Units.val_one, one_mul]
      exact eL z hy
    · rw [hb, Units.val_one, push_one]
      exact eM z hy
  obtain ⟨C, hC, bound⟩ := a.compact_movingBounds b forgotten poly π onto
    (J := J) (S := S) w.W comp w hb id L M cL cM
    (fun v _ z _ => ⟨(dL z).trans (dL v).symm, (dM z).trans (dM v).symm⟩)
    land read ranks
  refine ⟨C, hC, ?_⟩
  intro v I X O Q hQ
  have atReturn := land v hQ.inside
  obtain ⟨⟨P₁, hp, ap, bp⟩, ⟨P₂, hq, aq, bq⟩⟩ := bound v hQ.inside
  exact ⟨⟨P₁, hp.trans (atReturn.active.trans hQ.active.symm), ap, bp⟩,
    ⟨P₂, hq.trans (atReturn.dormant.trans hQ.dormant.symm), aq, bq⟩⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
