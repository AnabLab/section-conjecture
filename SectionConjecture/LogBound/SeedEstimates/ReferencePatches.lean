import SectionConjecture.LogBound.SeedEstimates.VerticalPath
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortTrails

/-!
# Two-sided vertical patches on a marked line

Trmark 164–182 and trcal 289–312. Project the short steps from the
half-plane to the roof of the marked cover. Each original step gives
the two closed disks needed for its traversal in either direction.
Use the same finite set of disks for all choices of marked sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.MarkedLine

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Transport PeriodCalibration
open MarkedCharts Metric MovingGates.Vertical
open scoped Grid UpperHalfPlane

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {S : Bottom} {M : MarkedChart S}
    {b : TensorBand} {n : ℕ}

private theorem edges (r : Roof p) {x y : ℍ} (h : Jump p x y) :
    Jet.Edge r (r.q x) (r.q y) (4 * dist (p x).val (p y).val) ∧
    Jet.Edge r (r.q y) (r.q x) (4 * dist (p x).val (p y).val) := by
  obtain ⟨ne, f, cf, right, hx, hy⟩ := h
  let d := dist (p x).val (p y).val
  have hd : 0 < d := dist_pos.mpr ne
  have sub : ball (p y).val (8 * d) ⊆ ball (p x).val (16 * d) := by
    intro z hz
    have hz' : dist z (p y).val < 8 * d := hz
    apply mem_ball.mpr
    have hxy : dist (p y).val (p x).val = d := dist_comm _ _
    linarith [dist_triangle z (p y).val (p x).val]
  have val (z) (hz : z ∈ ball (p x).val (16 * d)) : (r.b (r.q (f z))).val = z := by
    rw [r.comm]
    exact congrArg (@Prod.snd Unit ℂ) (right z hz)
  have cont : ContinuousOn (r.q ∘ f) (ball (p x).val (16 * d)) :=
    r.q_hol.continuous.comp_continuousOn cf
  unfold Jet.Edge
  rw [r.comm, r.comm]
  refine ⟨⟨le_rfl, 8 * d, ?_, r.q ∘ f, cont.mono sub,
    fun z hz => val z (sub hz), congrArg r.q hx, congrArg r.q hy⟩,
    ⟨by rw [dist_comm], 16 * d, ?_, r.q ∘ f, cont, val, congrArg r.q hy, congrArg r.q hx⟩⟩
  · exact mul_lt_mul_of_pos_right (by norm_num) hd
  · exact mul_lt_mul_of_pos_right (by norm_num) hd

private theorem safe {r : Roof p} {x y : r.T} {d : ℝ} (e : Jet.Edge r x y d) :
    closedBall (r.b y).val d ⊆ (U : Set ℂ) := by
  obtain ⟨-, c, hc, f, -, val, -⟩ := e
  intro z hz
  exact (val z (closedBall_subset_ball hc hz)) ▸ (r.b (f z)).property

/-- One compact family of disks for the actual marking of every vertex.
Only the sequence of deck elements changes when other sheets are used. -/
theorem patches (m : MarkedLine M p b) (v : Fin (n + 1) → ℍ)
    (short : ∀ i : Fin n, Jump p (v i.castSucc) (v i.succ) ∨
      Jump p (v i.succ) (v i.castSucc)) :
    ∃ F : Patches M m.base, ∀ (α : Fin (n + 1) → M.G) (j : Fin n),
      F.Along (M.F.push (α j.castSucc) (m.β (v j.castSucc)))
        (M.F.push (α j.succ) (m.β (v j.succ))) (α j.succ * (α j.castSucc)⁻¹) := by
  obtain ⟨c, hc⟩ := m.realize
  have eq : c.base = m.base := by
    rw [← c.u.base (c.r.q (v 0)), hc.eval, m.fixed]
  suffices h : ∃ F : Patches M c.base, ∀ (α : Fin (n + 1) → M.G) (j : Fin n),
      F.Along (M.F.push (α j.castSucc) (m.β (v j.castSucc)))
        (M.F.push (α j.succ) (m.β (v j.succ))) (α j.succ * (α j.castSucc)⁻¹) by
    rwa [eq] at h
  let t := c.r.q ∘ v
  let d := fun j : Fin n => 4 * dist (p (v j.castSucc)).val (p (v j.succ)).val
  have step (j : Fin n) : Jet.Edge c.r (t j.castSucc) (t j.succ) (d j) ∧
      Jet.Edge c.r (t j.succ) (t j.castSucc) (d j) := by
    rcases short j with h | h
    · exact edges c.r h
    · unfold d
      rw [dist_comm]
      exact (edges c.r h).symm
  let dest := fun j : Fin n => ((c.r.b (t j.succ)).val, d j)
  let src := fun j : Fin n => ((c.r.b (t j.castSucc)).val, d j)
  let K := Set.range dest ∪ Set.range src
  have compact : IsCompact K :=
    ((Set.finite_range dest).union (Set.finite_range src)).isCompact
  have ok : ∀ za ∈ K, closedBall za.1 za.2 ⊆ (U : Set ℂ) := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact safe (step j).1
    · exact safe (step j).2
  refine ⟨⟨U, ℍ, p, c.r, c.u, K, compact, ok⟩, fun α j =>
    ⟨t j.castSucc, t j.succ, α j.castSucc, α j.succ, d j, d j, ?_, ?_, rfl,
      .inl ⟨j, rfl⟩, (step j).1, .inr ⟨j, rfl⟩, (step j).2⟩⟩
  · exact congrArg (M.F.push _) (hc.eval _).symm
  · exact congrArg (M.F.push _) (hc.eval _).symm

end

end SectionConjecture.LogBound.SeedEstimates.MarkedLine
