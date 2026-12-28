import SectionConjecture.LogBound.SeedEstimates.JetMarkedDiscs
import SectionConjecture.LogBound.SeedEstimates.MovingDisplacement

/-!
# Moving-frame estimates in the ordinary coordinates of a marked path

Use proximity along the path to select the sheet, then charge only
the endpoint displacement. Both frames are chosen before the path,
the two return labels and the direction of the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide PeriodFlags
open FlagInterpolation (Tape)

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {E : Subtype P}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}

def JetChart.OnPath {I : Type} [Fintype I] [DecidableEq I] (c : JetChart t E.1)
    (W : Set E.1.Mark) (T : EmbeddingReturn E.1 → Tape ℂ I) (deg : I → ℤ)
    (M : EmbeddingReturn E.1 → BlockFrame I) (r C : ℝ) : Prop :=
  (∀ u, (M u).degree = deg) ∧ (∀ u : EmbeddingReturn E.1, u.y ∈ W → (M u).tape = T u) ∧
    ∀ {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
      (m : Z → E.1.Mark) (_ : Continuous m) (a b : Z),
      (∀ w, m w ∈ W) → (∀ w, ‖c.ordinarySlots (m w) - c.ordinarySlots (m a)‖ < r) →
      ∀ u v : EmbeddingReturn E.1, u.y = m a → v.y = m b →
        ∀ i j, ‖(M v).mat i j - (M u).mat i j‖ ≤
          C * ‖c.ordinarySlots (m b) - c.ordinarySlots (m a)‖

variable [Tangent.Current] {D : Subtype P} {N : Generators D} {B : Tests N}

set_option maxHeartbeats 400000 in
theorem JetChart.moving_on_paths_bounded (c : JetChart t E.1)
    (s : LivePlan (admissible D B.selection) E) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ y ∈ W, E.1.eval y x ≠ 0) →
      ∃ (M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
        c.OnPath (E := E) W s.activeAtMark a M r C ∧
        c.OnPath (E := E) W (fun v => quiescent (s.root.shot v).H) b L r C ∧
        ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : EmbeddingReturn E.1, u.y ∈ W →
          (M u).Bounded K₀ ∧ (L u).Bounded K₀ := by
  obtain ⟨x, hx, a, b, frame⟩ := s.moving_displacement_bounded
  obtain ⟨y, hy, balls⟩ := c.marked_discs (E := E) x hx
  refine ⟨y, hy, a, b, fun W ne hc reg => ?_⟩
  obtain ⟨V, r, sub, vn, vc, vx, hr, discs⟩ := balls W ne hc reg
  obtain ⟨M, L, C, _, active, dormant, K₀, hk, bound⟩ := frame V vn vc vx
  have use_frame {T : EmbeddingReturn E.1 → Tape ℂ s.root.n.α}
      {deg : s.root.n.α → ℤ} {Q : EmbeddingReturn E.1 → BlockFrame s.root.n.α}
      (q : ReadsDisplacement (E := E) V T deg Q C) :
      c.OnPath (E := E) W T deg Q r (max 1 (C / r)) := by
    refine ⟨q.1, fun u hu => q.2.1 u (sub hu), ?_⟩
    intro Z _ _ m cm z w stay near u v hu hv i j
    obtain ⟨p, hp, start, finish⟩ := discs m cm z w stay near
    let δ := ‖c.ordinarySlots (m w) - c.ordinarySlots (m z)‖
    have hδ : ‖(δ : ℂ)‖ = δ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have cost := q.2.2 r p hp (δ : ℂ) (hδ.trans_lt (near w)) u v
      (hu.trans start.symm) (hv.trans finish.symm) i j
    rw [hδ] at cost
    exact cost.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  exact ⟨M, L, r, max 1 (C / r), hr, le_max_left .., use_frame active, use_frame dormant,
    K₀, hk, fun u hu => bound u (sub hu)⟩

set_option maxHeartbeats 400000 in
theorem JetChart.moving_on_paths (c : JetChart t E.1)
    (s : LivePlan (admissible D B.selection) E) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ y ∈ W, E.1.eval y x ≠ 0) →
      ∃ (M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
        c.OnPath (E := E) W s.activeAtMark a M r C ∧
        c.OnPath (E := E) W (fun v => quiescent (s.root.shot v).H) b L r C := by
  obtain ⟨x, hx, a, b, read⟩ := c.moving_on_paths_bounded (E := E) s
  refine ⟨x, hx, a, b, fun W ne hc reg => ?_⟩
  obtain ⟨M, L, r, C, hr, hC, active, dormant, _⟩ := read W ne hc reg
  exact ⟨M, L, r, C, hr, hC, active, dormant⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
