import SectionConjecture.LogBound.SeedEstimates.ColdCoordinates
import SectionConjecture.LogBound.SeedEstimates.LandingSource
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp

/-!
# The original principal open suffices for all cold windows

Fix the order on the original window. The coordinate change of the
cold image is constant on the disc. Its numbered matrix multiplies the
analytic frame on the left, preserving the radius and degree list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push std push_mul)
open Transport Function Filter Topology
open scoped Matrix.Norms.Elementwise

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {p : CentralPlan ok D X F s}
    {C : Matrix s.root.n J ℚ} (c : ColdCoordinates p C)

namespace ColdCoordinates

/-- Choose once, before the compact sets. -/
def numbering : s.root.n.α ≃ J :=
  Fintype.equivOfCardEq (((injective_mulVec_iff_rank c.q.β).mp
    (minj_of_leftInverse c.right)).symm.trans ((surjective_mulVec_iff_rank c.q.β).mp c.onto))

set_option maxHeartbeats 400000 in
/-- Apply the same constant change at every point and at zero. -/
theorem window_read {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    (w : (s.table π onto).Window s.plan) (hs : w.Specializes) :
    ∃ u : (c.live.table π onto).Window c.live.plan,
      (∃ hm : u.m = w.m, u.order = (finCongr hm).trans (w.order.trans c.numbering) ∧
        u.deg = w.deg ∘ finCongr hm) ∧ u.W = w.W ∧ u.b = 1 ∧ u.N = w.N ∧
        u.Specializes ∧ u.SourceGoal ∧ u.r = w.r ∧
        ∀ v ∈ w.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < w.r →
          push (basisMap ℂ u.order) (u.F v z) =
            push (c.q.β.map (algebraMap ℚ ℂ)) (push (basisMap ℂ w.order) (w.F v z)) := by
  let T : Matrix J s.root.n.α ℂ := c.q.β.map (algebraMap ℚ ℂ)
  have ht : Bijective T.mulVecLin :=
    ⟨(injective_mulVec_map_iff ..).mpr (minj_of_leftInverse c.right),
      (surjective_mulVec_map_iff ..).mpr c.onto⟩
  let i : Fin w.m ≃ s.root.n.α := w.order
  let f : Fin w.m ≃ J := i.trans c.numbering
  let A : Matrix (Fin w.m) (Fin w.m) ℂ := basisMap ℂ f.symm * (T * basisMap ℂ i)
  have hA : IsUnit A := mulVec_injective_iff_isUnit.mp
    (mbij_mul (mbij_basisMap f.symm) (mbij_mul ht (mbij_basisMap i))).1
  obtain ⟨L, hL, bound⟩ := w.bounds.left_mul (K := max ‖A‖ ‖A⁻¹‖) (fun _ => A)
    (fun _ _ => hA)
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A).trans (le_max_left _ _))
    (fun _ _ _ _ => (norm_entry_le_entrywise_sup_norm A⁻¹).trans (le_max_right _ _))
  have move (v z) : push (basisMap ℂ f) (push (A * w.Ψ v z) (std w.deg)) =
      push T (push (basisMap ℂ i) (push (w.Ψ v z) (std w.deg))) := by
    have eq : basisMap ℂ f * A = T * basisMap ℂ i := by
      unfold A
      rw [← Matrix.mul_assoc, basisMap_mul_symm, Matrix.one_mul]
    rw [push_mul A, ← push_mul, eq, push_mul]
  let u : (c.live.table π onto).Window c.live.plan := {
    m := w.m
    order := f
    b := 1
    W := w.W
    deg := w.deg
    r := w.r
    C := L
    hr := w.hr
    hC := hL.le
    F := fun v z => push (A * w.Ψ v z) (std w.deg)
    Ψ := fun v z => A * w.Ψ v z
    bounds := bound
    shows := fun v hv z _ hz => ⟨(bound v hv z hz).2.1, rfl⟩
    branch := by
      intro v hv
      obtain ⟨G, hG, eq⟩ := w.branch v hv
      refine ⟨fun z => push T (G z), Puncture.map c.arrow c.agrees c.onto hG, ?_⟩
      have ball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) w.r :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 w.hr)
      filter_upwards [eq, ball, self_mem_nhdsWithin] with z hz hr hn
      rw [hz, ← (w.shows v hv z hn (by simpa using hr)).eq]
      exact (move v z).symm
    N := w.N
    hodge := by
      intro v hv
      have eq := c.dormant v
      simp only [PointComparison.H, quiescent_mu] at eq
      change FlagInterpolation.Fits w.N (c.live.root.shot v).M.F
      rw [eq]
      exact (w.hodge v hv).image ht.2 }
  have spec : u.Specializes := by
    intro v hv
    obtain ⟨anti, eq⟩ := hs v hv
    constructor
    · change Antitone (c.live.root.flag ℂ (D.1.eval v.y)).sp
      rw [c.sp]
      exact fun _ _ hij => Submodule.map_mono (anti hij)
    · change push (c.live.root.shot v).P.val (c.live.root.flag ℂ (D.1.eval v.y)).sp =
        push (basisMap ℂ f) (push (A * w.Ψ v 0) (std w.deg))
      rw [c.active, move]
      exact congrArg (push T) eq
  refine ⟨u, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, spec,
    (fun _ => ⟨u.makeSource, spec, fun _ _ hm q => u.ordinary spec hm q⟩), rfl, ?_⟩
  intro v hv z hz hr
  rw [← (w.shows v hv z hz hr).eq]
  exact move v z

set_option maxHeartbeats 400000 in
/-- Apply the same constant change at every point and at zero. -/
theorem window {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    (w : (s.table π onto).Window s.plan) (hs : w.Specializes) :
    ∃ u : (c.live.table π onto).Window c.live.plan,
      (∃ hm : u.m = w.m, u.order = (finCongr hm).trans (w.order.trans c.numbering) ∧
        u.deg = w.deg ∘ finCongr hm) ∧ u.W = w.W ∧ u.b = 1 ∧ u.N = w.N ∧
        u.Specializes ∧ u.SourceGoal := by
  obtain ⟨u, ho, hW, hb, hn, spec, src, _⟩ := c.window_read (π := π) (onto := onto) w hs
  exact ⟨u, ho, hW, hb, hn, spec, src⟩

end ColdCoordinates

set_option maxHeartbeats 400000 in
/-- Obtain the principal open for all subsequent choices of the output
panel, central restriction and cold coordinates on the same live plan. -/
theorem LivePlan.before_cold_open [HodgeMetric.Rules] {d : Subtype P} {N : Generators d} {B : Tests N}
    (l : LivePlan (admissible d B.selection) D)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π) :
    ∃ x : D.1.A, x ≠ 0 ∧ ∃ (n m : ℕ) (e : Fin m ≃ l.root.n.α) (k : Fin m → ℤ),
      ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        {X : Panel 2 D.1 I} {F : ModuleFlag K I}
        {p : CentralPlan (admissible d B.selection) D X F l}
        {C : Matrix l.root.n J ℚ} (cold : ColdCoordinates p C)
        (W : Set D.1.Mark), W.Nonempty → IsCompact W → (∀ z ∈ W, D.1.eval z x ≠ 0) →
        ∃ w : (cold.live.table π onto).Window cold.live.plan, (∃ hm : w.m = m,
          w.order = (finCongr hm).trans (e.trans cold.numbering) ∧ w.deg = k ∘ finCongr hm) ∧
          w.W = {v | v.y ∈ W} ∧ w.b = 1 ∧ w.N = n ∧ w.Specializes ∧ w.SourceGoal := by
  obtain ⟨_, _, x, hx, n, m, e, k, land⟩ := LivePlan.landing_source.{0,0} (B := B) l π onto 1
  refine ⟨x, hx, n, m, e, k, ?_⟩
  intro I J _ _ _ _ X F p C cold W ne comp reg
  obtain ⟨_, _, _, _, _, _, _, w, order, hw, _, hn, spec, _, _⟩ := land W ne comp reg
  obtain ⟨u, ⟨he, hu, hk⟩, hset, hb, hN, spec', src⟩ := cold.window (π := π) (onto := onto) w spec
  obtain ⟨hm, he₀, hk₀⟩ := order
  subst m
  refine ⟨u, ⟨he, ?_, ?_⟩, hset.trans hw, hb, hN.trans hn, spec', src⟩
  · rw [hu, he₀] <;> rfl
  · rw [hk, hk₀] <;> rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
