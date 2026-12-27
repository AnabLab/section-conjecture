import SectionConjecture.LogBound.SeedEstimates.VertexChanges
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks

/-!
# Horizontal lifts from the evaluated wire

The first clearance test locates the initial marked point. Every other
stop admits a lift by the same edge tests. End the trip on the chosen
initial lift, using closure of the issued sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open MarkedCharts DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (wet : w.Wet) (θ : Spin)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T} {D k : ℝ}

local notation "δ" => evalMarkings σ (w.palette θ) (wet θ)

/-- Affine estimates on the actual complex line. They involve no
choices of lifts or Hodge labels. -/
def StopEdges (U : TopologicalSpace.Opens ℂ) (D k : ℝ) : Prop :=
  ∀ j : Fin w.r.n, Edges U (δ j.castSucc (Jet.coord w.S.C w.M.F))
    (δ j.succ (Jet.coord w.S.C w.M.F)) D k

/-- The endpoint and every intermediate lift on the *same* marked
half-plane. In particular the initial flag is in the admissible region
used to compare the horizontal grid with its two anchors. -/
theorem stop_lifts (s : HyperbolicMarking P t) (m : MarkedLine w.M s.p b)
    (initial : m.β s.start = δ 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (long : 0 < w.r.n) (edges : StopEdges wet θ (P.U t) D k) :
    P.Admits D k s.atMark ∧
    ∃ y : Fin (w.r.n + 1) → ℍ, y 0 = s.start ∧ y (Fin.last w.r.n) = s.start ∧
      (∀ j, δ j (Jet.coord w.S.C w.M.F) = (s.p (y j)).val) ∧
      ∀ j : Fin w.r.n, Edges (P.U t) (s.p (y j.castSucc)) (s.p (y j.succ)) D k := by
  let f := fun j => δ j (Jet.coord w.S.C w.M.F)
  have origin : f 0 = (s.p s.start).val := by
    unfold f
    rw [← initial, m.coord]
  have ends (j : Fin (w.r.n + 1)) (e : j = 0 ∨ j = Fin.last w.r.n) :
      f j = (s.p s.start).val := by
    rcases e with rfl | rfl
    · exact origin
    · simpa only [f, eval_closed wet θ closed] using origin
  constructor
  · have h : Edges (P.U t) (f 0) _ D k := edges ⟨0, long⟩
    rw [origin] at h
    refine ⟨?_, ?_⟩
    · rw [HyperbolicMarking.atMark, s.loft.coord]
      exact h.left
    · rw [HyperbolicMarking.atMark, s.loft.coord, s.loft.base]
      exact h.ball_left
  have stop (j : Fin (w.r.n + 1)) :
      ∃ z : ℍ, ((j = 0 ∨ j = Fin.last w.r.n) → z = s.start) ∧ f j = (s.p z).val := by
    by_cases h : j = 0 ∨ j = Fin.last w.r.n
    · exact ⟨s.start, fun _ => rfl, ends j h⟩
    have mem : f j ∈ P.U t := by
      cases j using Fin.cases with
      | zero => exact (h (.inl rfl)).elim
      | succ i => exact (edges i).ball_right (Metric.mem_ball_self (Real.exp_pos _))
    obtain ⟨z, hz⟩ := s.fleet.surj ⟨f j, mem⟩
    exact ⟨z, fun e => (h e).elim, (congrArg Subtype.val hz).symm⟩
  choose y he hy using stop
  refine ⟨y, he 0 (.inl rfl), he _ (.inr rfl), hy, fun j => ?_⟩
  rw [← hy, ← hy]
  exact edges j

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
