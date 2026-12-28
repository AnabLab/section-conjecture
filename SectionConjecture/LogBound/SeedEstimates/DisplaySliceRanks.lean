import SectionConjecture.LogBound.SeedEstimates.TargetRankOpen
import SectionConjecture.LogBound.JointPlan.Centres.MovingSliceRanks
import SectionConjecture.LogBound.SeedEstimates.DisplayReadings
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# The four moving ranks on one open, before the choice of lifts

The three coordinate tests on the target and the test on the forgotten
kernel are ordinary column computations. The two readings below are
the actual central flags, so no extension data on the window is needed.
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
private theorem target_lands (w : (a.cold.live.table π onto).Window a.cold.live.plan)
    (v : EmbeddingReturn D.1)
    (L M : BlockFrame a.W.α) (hb : w.b = 1) (land : w.Lands v L.tape M.tape) :
    (∀ r P' D', (∃ z, b.movingVector z P' D' ∈ L.tape r) ↔
      Sum.elim P' D' ∈ push (Y.P v.y).val (p.evaluate (D.1.eval v.y)) r) ∧
    (∀ r P' D', (∃ z, b.movingVector z P' D' ∈ M.tape r) ↔
      Sum.elim P' D' ∈ quiescent (v.shot Y).H r) := by
  have eqL : L.tape = push (a.cold.live.root.shot v).P.val
      (a.cold.live.root.flag ℂ (D.1.eval v.y)).sp := by
    rw [land.active, hb, Units.val_one, one_mul] <;> rfl
  have eqM : M.tape = quiescent (a.cold.live.root.shot v).H := by
    rw [land.dormant, hb, Units.val_one, push_one] <;> rfl
  constructor
  · refine a.moving_read b (A := L.tape)
      (T := push (Y.P v.y).val (p.evaluate (D.1.eval v.y))) ?_
    rw [eqL, a.cold.active v, ← push_mul, ← Matrix.map_mul, a.cold.right,
      Matrix.map_one _ (map_zero _) (map_one _), push_one]
    exact p.active v
  · refine a.moving_read b (A := M.tape) (T := quiescent (v.shot Y).H) ?_
    rw [eqM, a.cold.dormant v, ← push_mul, ← Matrix.map_mul, a.cold.right,
      Matrix.map_one _ (map_zero _) (map_one _), push_one,
      PointComparison.H, PointComparison.H, quiescent_mu, quiescent_mu]
    exact p.dormant v

set_option maxHeartbeats 400000 in
/-- On one open all four intersection ranks agree at any two returns
of any window with the identity marking. -/
theorem slice_ranks_open (charts : s.ReturnCharts)
    (stable : ∀ m z, ∀ x ∈ jetCut h d R m, (Y.P z).val *ᵥ x ∈ jetCut h d R m) :
    ∃ e : D.1.A, e ≠ 0 ∧ ∀ (w : (a.cold.live.table π onto).Window a.cold.live.plan),
      w.b = 1 → ∀ (v u : EmbeddingReturn D.1),
      D.1.eval v.y e ≠ 0 → D.1.eval u.y e ≠ 0 →
      ∀ L M L' M' : BlockFrame a.W.α, w.Lands v L.tape M.tape → w.Lands u L'.tape M'.tape →
      ∀ r q : ℤ, 1 ≤ q → q ≤ 4 →
        (a.side b forgotten poly).movingIntersection L r q =
          (a.side b forgotten poly).movingIntersection L' r q ∧
        (a.side b forgotten poly).movingIntersection M r q =
          (a.side b forgotten poly).movingIntersection M' r q := by
  classical
  let modes : Finset Preliminary := {.full, .constant, .zero, .scalar}
  have all (m : Preliminary) : m ∈ modes := by cases m <;> simp [modes]
  choose t ht dim using fun m : Preliminary => p.target_ranks_open charts
    (jetTest D.1.A h d R m) (jetCut h d R m)
    (fun z => jetTest_ker (h := h) (d := d) (R := R) (D.1.eval z) m) (stable m)
  obtain ⟨k, hk, kernel⟩ := a.kernelRanks_of_charts b forgotten poly charts
  refine ⟨k * ∏ m ∈ modes, t m,
    mul_ne_zero (ne_zero_of_map hk) (Finset.prod_ne_zero_iff.mpr fun m _ => ht m), ?_⟩
  intro w hb v u hv hu L M L' M' lv lu r q lo hi
  rw [_root_.map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hv hu
  have ker := kernel π onto w w v u hb hb hv.1 hu.1
  obtain ⟨l, m⟩ := a.target_lands b π onto w v L M hb lv
  obtain ⟨l', m'⟩ := a.target_lands b π onto w u L' M' hb lu
  have hkL (j : ℤ) : finrank ℂ ((a.side b forgotten poly).forgottenTape L j) =
      finrank ℂ ((a.side b forgotten poly).forgottenTape L' j) := by
    change (a.side b forgotten poly).kernelRank L.tape j =
      (a.side b forgotten poly).kernelRank L'.tape j
    rw [lv.active, lu.active]
    exact ker.active j
  have hkM (j : ℤ) : finrank ℂ ((a.side b forgotten poly).forgottenTape M j) =
      finrank ℂ ((a.side b forgotten poly).forgottenTape M' j) := by
    change (a.side b forgotten poly).kernelRank M.tape j =
      (a.side b forgotten poly).kernelRank M'.tape j
    rw [lv.dormant, lu.dormant]
    exact ker.dormant j
  have hr (mode : Preliminary) (j : ℤ) :=
    dim mode v u (hv.2 mode (all mode)) (hu.2 mode (all mode)) j
  exact ⟨(a.side b forgotten poly).movingIntersection_target_eq L L'
    (push (Y.P v.y).val (p.evaluate (D.1.eval v.y)))
    (push (Y.P u.y).val (p.evaluate (D.1.eval u.y))) l l' hkL
    (fun mode j => (hr mode j).1) r q lo hi,
    (a.side b forgotten poly).movingIntersection_target_eq M M'
    (quiescent (v.shot Y).H) (quiescent (u.shot Y).H) m m' hkM
    (fun mode j => (hr mode j).2) r q lo hi⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
