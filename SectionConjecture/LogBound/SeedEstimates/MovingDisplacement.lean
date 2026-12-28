import SectionConjecture.LogBound.SeedEstimates.RegularRootDiscs

/-!
# A common open for displacement of both moving frames

The two degree functions and the principal open are fixed before
either compact window. On a given window the constant is uniform in
the lift, the direction and the disc. The endpoints need only have
the prescribed landings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide
open FlagInterpolation (Tape)

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

def ReadsDisplacement {I : Type} [Fintype I] [DecidableEq I]
    (W : Set E.1.Mark) (T : EmbeddingReturn E.1 → Tape ℂ I)
    (deg : I → ℤ) (M : EmbeddingReturn E.1 → BlockFrame I) (C : ℝ) : Prop :=
  (∀ u, (M u).degree = deg) ∧ (∀ u : EmbeddingReturn E.1, u.y ∈ W → (M u).tape = T u) ∧
    ∀ (r : ℝ) (p : ℂ → EmbeddingReturn E.1), MarkDisc (E := E) W r p →
      ∀ z : ℂ, ‖z‖ < r → ∀ u v : EmbeddingReturn E.1, u.y = (p 0).y → v.y = (p z).y →
        ∀ i j, ‖(M v).mat i j - (M u).mat i j‖ ≤ C / r * ‖z‖

private theorem reads_of_frame {I : Type} [Fintype I] [DecidableEq I]
    {W : Set E.1.Mark} {T : EmbeddingReturn E.1 → Tape ℂ I}
    {deg : I → ℤ} {M : EmbeddingReturn E.1 → BlockFrame I} {C D : ℝ}
    (dM : ∀ u, (M u).degree = deg) (rd : ∀ u : EmbeddingReturn E.1, u.y ∈ W → (M u).tape = T u)
    (same : ∀ u v : EmbeddingReturn E.1, u.y ∈ W → u.y = v.y → (M u).mat = (M v).mat)
    (move : FrameDisplacement (E := E) W M C) (le : C ≤ D) :
    ReadsDisplacement (E := E) W T deg M D := by
  refine ⟨dM, rd, fun r p hp z hz u v hu hv i j => ?_⟩
  have hr := (norm_nonneg z).trans_lt hz
  rw [← same (p z) v (hp.stays z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)) hv.symm,
    ← same (p 0) u (hp.stays 0 (Metric.mem_ball_self hr)) hu.symm]
  exact (move r p hp z hz i j).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right le hr.le) (norm_nonneg z))

theorem LivePlan.moving_displacement_bounded (s : LivePlan (admissible d B.selection) E) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ (M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (C : ℝ), 1 ≤ C ∧
        ReadsDisplacement (E := E) W s.activeAtMark a M C ∧
        ReadsDisplacement (E := E) W (fun z => quiescent (s.root.shot z).H) b L C ∧
        ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : EmbeddingReturn E.1, u.y ∈ W →
          (M u).Bounded K₀ ∧ (L u).Bounded K₀ := by
  obtain ⟨x, hx, a, active⟩ := s.regular_active.on_window_bounded
  obtain ⟨y, hy, b, dormant⟩ := s.regular_dormant.on_window_bounded
  refine ⟨x * y, mul_ne_zero hx hy, a, b, fun W hw hc reg => ?_⟩
  have h (t) (ht : t ∈ W) : E.1.eval t x ≠ 0 ∧ E.1.eval t y ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff] using reg t ht
  obtain ⟨M, C, hc', dM, rd, sm, mv, K₁, hk, hm⟩ := active W hw hc (fun t ht => (h t ht).1)
  obtain ⟨L, D, _, dL, rl, sl, ml, K₂, _, hl⟩ := dormant W hw hc (fun t ht => (h t ht).2)
  refine ⟨M, L, max C D, hc'.trans (le_max_left ..),
    reads_of_frame (E := E) dM rd sm mv (le_max_left ..),
    reads_of_frame (E := E) dL rl sl ml (le_max_right ..),
    max K₁ K₂, hk.trans (le_max_left ..), fun u hu => ?_⟩
  exact ⟨fun i j => ⟨(hm u hu i j).1.trans (le_max_left ..),
    (hm u hu i j).2.trans (le_max_left ..)⟩,
    fun i j => ⟨(hl u hu i j).1.trans (le_max_right ..), (hl u hu i j).2.trans (le_max_right ..)⟩⟩

theorem LivePlan.moving_displacement (s : LivePlan (admissible d B.selection) E) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ a b : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ (M L : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (C : ℝ), 1 ≤ C ∧
        ReadsDisplacement (E := E) W s.activeAtMark a M C ∧
        ReadsDisplacement (E := E) W (fun z => quiescent (s.root.shot z).H) b L C := by
  obtain ⟨x, hx, a, b, fits⟩ := s.moving_displacement_bounded
  refine ⟨x, hx, a, b, fun W hw hc reg => ?_⟩
  obtain ⟨M, L, C, hC, active, dormant, _⟩ := fits W hw hc reg
  exact ⟨M, L, C, hC, active, dormant⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
