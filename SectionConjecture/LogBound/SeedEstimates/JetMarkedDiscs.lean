import SectionConjecture.LogBound.MarkedCharts.CompactMarkedBalls
import SectionConjecture.LogBound.PeriodFlags.ChartBasis
import SectionConjecture.LogBound.SeedEstimates.JetOpen
import SectionConjecture.LogBound.SeedEstimates.RegularRootDiscs
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Discs through the ideal and displaced returns on the terminal desk

One principal open and one radius on each compact window work for all
short paths. The displacement argument is the norm of the actual change
in ordinary coordinates. Its direction need not be fixed in advance.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open MarkedCharts PeriodFlags Metric

variable {h d R : ℕ} {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {E : Subtype P} {S : FlagData K h} {t : FrameData S d R}

/-- The affine chord at speed at most one, including coincident endpoints. -/
private theorem unit_chord (u v : Fin h → ℂ) :
    ∃ f : ℂ → Fin h → ℂ, f 0 = u ∧ f (‖v - u‖ : ℂ) = v ∧
      ∀ z, dist (f z) u ≤ ‖z‖ ∧ AnalyticAt ℂ f z := by
  let w := (‖v - u‖ : ℂ)⁻¹ • (v - u)
  have norm : ‖w‖ ≤ 1 := by
    by_cases hv : v - u = 0
    · simp [w, hv]
    · exact (norm_smul_inv_norm (𝕜 := ℂ) hv).le
  have finish : (‖v - u‖ : ℂ) • w = v - u := by
    by_cases hv : v - u = 0
    · simp [w, hv]
    · exact smul_inv_smul₀ (show (‖v - u‖ : ℂ) ≠ 0 by simp [hv]) _
  refine ⟨fun z => u + z • w, by simp, by dsimp only; rw [finish, add_comm, sub_add_cancel], fun z => ⟨?_, ?_⟩⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) norm
  · exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

/-- The tuple whose changes control the period and both regular frames. -/
def JetChart.ordinarySlots {D : Desk K} (c : JetChart t D) (m : D.Mark) : Fin h → ℂ :=
  slotsAt (H := D.toHall) (fun j => c.entry (.inl j)) m

private theorem disc_on_ball {x : Fin h → E.1.A} {V : Set E.1.Mark} {r : ℝ}
    {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {m : T → E.1.Mark}
    (cm : Continuous m) (a b : T) (hb : MarkedBall x V r (m a))
    (inv : ∀ u, MarkedInverse x (m u))
    (small : ∀ u, ‖slotsAt x (m u) - slotsAt x (m a)‖ < r) :
    ∃ p : ℂ → EmbeddingReturn E.1, MarkDisc (E := E) V r p ∧
      (p 0).y = m a ∧
      (p (‖slotsAt x (m b) - slotsAt x (m a)‖ : ℂ)).y = m b := by
  obtain ⟨g, follows, hg⟩ := hb.follow cm a inv small
  obtain ⟨f, start, finish, hf⟩ := unit_chord (slotsAt x (m a)) (slotsAt x (m b))
  have inside (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :=
    hg (f z) (mem_ball.mpr ((hf z).1.trans_lt (mem_ball_zero_iff.mp hz)))
  refine ⟨fun z => ⟨g (f z), g (f z), RingHom.id _, rfl⟩, ⟨fun z hz => (inside z hz).1,
    fun z hz => (inside z hz).2.1.comp (hf z).2.continuousAt,
    fun z hz b => ((inside z hz).2.2 b).comp (hf z).2⟩, ?_, ?_⟩
  · exact (congrArg g start).trans (follows a)
  · exact (congrArg g finish).trans (follows b)

set_option maxHeartbeats 400000 in
/-- The auxiliary denominator is selected before the window. The enlarged
window stays in the prescribed open, for instance the joint open of the
two regular frames. No lift or endpoint is used to choose the radius. -/
theorem JetChart.marked_discs (c : JetChart t E.1) (x : E.1.A) (hx : x ≠ 0) :
    ∃ s : E.1.A, s ≠ 0 ∧ ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ m ∈ W, E.1.eval m s ≠ 0) →
      ∃ (V : Set E.1.Mark) (r : ℝ), W ⊆ V ∧ V.Nonempty ∧ IsCompact V ∧
        (∀ m ∈ V, E.1.eval m x ≠ 0) ∧ 0 < r ∧
        ∀ {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
          (m : T → E.1.Mark) (_ : Continuous m) (a b : T),
          (∀ u, m u ∈ W) → (∀ u, ‖c.ordinarySlots (m u) - c.ordinarySlots (m a)‖ < r) →
          ∃ p : ℂ → EmbeddingReturn E.1, MarkDisc (E := E) V r p ∧
            (p 0).y = m a ∧
            (p (‖c.ordinarySlots (m b) - c.ordinarySlots (m a)‖ : ℂ)).y = m b := by
  let z := fun j : Fin h => c.entry (.inl j)
  have basis : IsTranscendenceBasis ℚ (fun j => E.1.val (z j)) := by
    simp only [z, c.value, FrameData.val]
    exact S.isTranscendenceBasis
  obtain ⟨s, hs, inv⟩ := marked_inverses (H := E.1.toHall) E.1.val E.1.inj z basis
  refine ⟨s * x, mul_ne_zero hs hx, fun W ne compact reg => ?_⟩
  let U := {m : E.1.Mark | E.1.eval m x ≠ 0}
  have op : IsOpen U :=
    isOpen_ne_fun ((Sol.continuous_apply x).comp E.1.loc.continuous) continuous_const
  have good (m) (hm : m ∈ W) : E.1.eval m s ≠ 0 ∧ E.1.eval m x ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using reg m hm
  have regular (m) (hm : m ∈ W) := inv m (good m hm).1
  obtain ⟨V, r, cv, vu, pos, balls⟩ :=
    compact_marked_balls compact op (fun m hm => (good m hm).2) regular
  have sub : W ⊆ V := by
    intro m hm
    obtain ⟨g, start, hg⟩ := balls m hm
    exact start ▸ (hg _ (mem_ball_self pos)).1
  refine ⟨V, r, sub, ne.mono sub, cv, fun m hm => vu hm, pos, ?_⟩
  intro T _ _ m cm a b stays small
  exact disc_on_ball (E := E) cm a b (balls _ (stays a)) (fun u => regular _ (stays u)) small

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
