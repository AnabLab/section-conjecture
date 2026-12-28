import SectionConjecture.LogBound.SeedEstimates.RegularRootMatrices
import SectionConjecture.LogBound.SeedEstimates.PeriodDisplacement

/-!
# Variation of a fixed regular root frame

Keep the same basis over a whole compact window. Analyticity on an
auxiliary disc follows from the period comparison and the quotient
formula in the localization. Thus the estimate compares actual columns,
without making any choices of splittings at the displaced point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres.WireSide MatrixAnalytic Filter Topology Metric
open FlagInterpolation (push std Tape)
open scoped Classical Matrix.Norms.Elementwise

private theorem analytic_away {R : Type} [CommRing R] {x : R} {z : ℂ}
    (φ : ℂ → R →+* ℂ) (ψ : ℂ → Localization.Away x →+* ℂ)
    (ha : ∀ a, AnalyticAt ℂ (fun t => φ t a) z)
    (hx : ∀ᶠ t in 𝓝 z, φ t x ≠ 0 ∧
      (ψ t).comp (algebraMap R (Localization.Away x)) = φ t)
    (y : Localization.Away x) : AnalyticAt ℂ (fun t => ψ t y) z := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj x y
  refine ((ha a).div ((ha x).pow n) (pow_ne_zero n hx.self_of_nhds.1)).congr ?_
  filter_upwards [hx] with t ht
  change φ t a / φ t x ^ n = ψ t y
  rw [div_eq_iff (pow_ne_zero _ ht.1), ← ht.2, RingHom.comp_apply, RingHom.comp_apply,
    ← map_pow, ← map_mul, h]

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {s : LivePlan (admissible d B.selection) E}
    {T : EmbeddingReturn E.1 → Tape ℂ s.root.n.α}

/-- Only the landing varies holomorphically. The additional labels on
the return do not carry any analytic structure. -/
structure MarkDisc (W : Set E.1.Mark) (r : ℝ) (p : ℂ → EmbeddingReturn E.1) : Prop where
  stays : ∀ t ∈ ball (0 : ℂ) r, (p t).y ∈ W
  cont : ∀ t ∈ ball (0 : ℂ) r, ContinuousAt (fun w => (p w).y) t
  hol : ∀ t ∈ ball (0 : ℂ) r, ∀ a, AnalyticAt ℂ (fun w => E.1.eval (p w).y a) t

def FrameDisplacement {I : Type} [Fintype I] [DecidableEq I]
    (W : Set E.1.Mark) (M : EmbeddingReturn E.1 → BlockFrame I) (C : ℝ) : Prop :=
  ∀ (r : ℝ) (p : ℂ → EmbeddingReturn E.1), MarkDisc (E := E) W r p →
    ∀ z : ℂ, ‖z‖ < r → ∀ i j, ‖(M (p z)).mat i j - (M (p 0)).mat i j‖ ≤ C / r * ‖z‖

private theorem displacement_of_hol {I : Type} [Fintype I] [DecidableEq I]
    {W : Set E.1.Mark} {M : EmbeddingReturn E.1 → BlockFrame I} {L : ℝ}
    (h : ∀ q : EmbeddingReturn E.1, q.y ∈ W → ∀ i j, ‖(M q).mat i j‖ ≤ L)
    (a : ∀ (r : ℝ) (p : ℂ → EmbeddingReturn E.1), MarkDisc (E := E) W r p →
      ∀ t ∈ ball (0 : ℂ) r, AnalyticAt ℂ (fun w => (M (p w)).mat) t) :
    FrameDisplacement (E := E) W M (max 1 (2 * L)) := by
  intro r p hp z hz i j
  let f := fun w => (M (p w)).mat i j
  have hr := (norm_nonneg _).trans_lt hz
  have hd : DifferentiableOn ℂ f (ball 0 r) :=
    fun t ht => ((a r p hp t ht).matrix_apply i j).differentiableAt.differentiableWithinAt
  have maps : Set.MapsTo f (ball (0 : ℂ) r) (closedBall (f 0) (max 1 (2 * L))) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    apply le_max_of_le_right
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h _ (hp.stays t ht) i j)
      (h _ (hp.stays 0 (mem_ball_self hr)) i j))
  simpa only [dist_eq_norm, sub_zero] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd maps (mem_ball_zero_iff.mpr hz)

set_option maxHeartbeats 400000 in
theorem LivePlan.RegularRoot.on_window_bounded (read : s.RegularRoot T) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ deg : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ (M : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (C : ℝ), 1 ≤ C ∧
        (∀ z, (M z).degree = deg) ∧ (∀ z : EmbeddingReturn E.1, z.y ∈ W → (M z).tape = T z) ∧
        (∀ u v : EmbeddingReturn E.1, u.y ∈ W → u.y = v.y → (M u).mat = (M v).mat) ∧
        FrameDisplacement (E := E) W M C ∧
        ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ z : EmbeddingReturn E.1, z.y ∈ W → (M z).Bounded K₀ := by
  obtain ⟨x, A, deg, hx, h⟩ := read
  refine ⟨x, hx, deg, fun W hw hc reg => ?_⟩
  let y := fun z : EmbeddingReturn E.1 => z.y
  let : TopologicalSpace (EmbeddingReturn E.1) := TopologicalSpace.induced y inferInstance
  have ind : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨comp, ev⟩ := compact_landings (E := E.1) ind hc
  have ne : {z : EmbeddingReturn E.1 | z.y ∈ W}.Nonempty := by
    obtain ⟨t, ht⟩ := hw
    exact ⟨⟨t, t, RingHom.id _, rfl⟩, ht⟩
  obtain ⟨ψ, hψ, cont⟩ := NodeFrame.lift_window (fun z => E.1.eval z.y) x ne
    (fun a => (ev a).continuousOn) (fun z hz => reg z.y hz)
  let V := fun z => (s.root.shot z).P.val * A.map (ψ z)
  let M (z : EmbeddingReturn E.1) : BlockFrame s.root.n.α :=
    if hz : z.y ∈ W then
      ⟨deg, V z, (s.root.shot z).P.isUnit.mul (h z (reg z.y hz) _ (hψ z hz)).1⟩
    else ⟨deg, 1, isUnit_one⟩
  have mat (z : EmbeddingReturn E.1) (hz : z.y ∈ W) : (M z).mat = V z := by simp only [M, dif_pos hz]
  have co : ContinuousOn V {z | z.y ∈ W} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (s.period_continuous ind.continuous).continuousOn.domRestrict.matrix_mul
      (continuous_matrix fun i j => (cont (A i j)).domRestrict)
  obtain ⟨L, bound⟩ := EntriesBounded.of_compact comp co
  have degM (z) : (M z).degree = deg := by unfold M; split <;> rfl
  refine ⟨M, max 1 (2 * L), le_max_left .., degM, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [BlockFrame.tape, mat _ hz, degM]
    exact (h z (reg z.y hz) _ (hψ z hz)).2
  · intro u v hu huv
    have hv : v.y ∈ W := by rw [← huv]; exact hu
    have e : Inseparable u v := ind.inseparable_iff.mp (Inseparable.of_eq huv)
    let S := {z : EmbeddingReturn E.1 | z.y ∈ W}
    have hsub : Inseparable (⟨u, hu⟩ : S) (⟨v, hv⟩ : S) :=
      (subtype_inseparable_iff _ _).mpr e
    rw [mat _ hu, mat _ hv]
    exact (hsub.map co.domRestrict).eq
  · apply displacement_of_hol (L := L)
    · intro z hz
      rw [mat z hz]
      exact bound z hz
    intro r p hp t ht
    have nh := isOpen_ball.mem_nhds ht
    have an : AnalyticAt ℂ (fun w => A.map (ψ (p w))) t := by
      refine analyticAt_matrix_iff.mpr fun i j => analytic_away
        (fun w => E.1.eval (p w).y) (fun w => ψ (p w)) (hp.hol t ht) ?_ (A i j)
      filter_upwards [nh] with w hw
      exact ⟨reg _ (hp.stays w hw), hψ _ (hp.stays w hw)⟩
    refine ((s.period_analytic nh hp.cont hp.hol).matrix_mul an).congr ?_
    filter_upwards [nh] with w hw
    exact (mat _ (hp.stays w hw)).symm
  · have ci : ContinuousOn (fun z => (V z)⁻¹) {z | z.y ∈ W} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun z => ?_
      have hu : IsUnit (V z) := by
        rw [← mat z z.property]
        exact (M z).unit
      have hi := continuousAt_matrix_inv (V z) (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero)
      exact hi.comp (f := fun p : {x : EmbeddingReturn E.1 | x.y ∈ W} => V p)
        (x := z) co.domRestrict.continuousAt
    obtain ⟨U, inv⟩ := EntriesBounded.of_compact comp ci
    refine ⟨max 1 (max L U), le_max_left .., fun z hz i j => ?_⟩
    rw [mat z hz]
    exact ⟨(bound z hz i j).trans (le_max_of_le_right (le_max_left ..)),
      (inv z hz i j).trans (le_max_of_le_right (le_max_right ..))⟩

theorem LivePlan.RegularRoot.on_window (read : s.RegularRoot T) :
    ∃ x : E.1.A, x ≠ 0 ∧ ∃ deg : s.root.n.α → ℤ, ∀ W : Set E.1.Mark,
      W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ (M : EmbeddingReturn E.1 → BlockFrame s.root.n.α) (C : ℝ), 1 ≤ C ∧
        (∀ z, (M z).degree = deg) ∧ (∀ z : EmbeddingReturn E.1, z.y ∈ W → (M z).tape = T z) ∧
        (∀ u v : EmbeddingReturn E.1, u.y ∈ W → u.y = v.y → (M u).mat = (M v).mat) ∧
        FrameDisplacement (E := E) W M C := by
  obtain ⟨x, hx, deg, fits⟩ := read.on_window_bounded
  refine ⟨x, hx, deg, fun W hw hc reg => ?_⟩
  obtain ⟨M, C, hc', dM, rd, sm, mv, _⟩ := fits W hw hc reg
  exact ⟨M, C, hc', dM, rd, sm, mv⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
