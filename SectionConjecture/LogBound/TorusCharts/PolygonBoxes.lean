import SectionConjecture.LogBound.TorusCharts.PathBoxes
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Basic

/-!
# The time parameter of a broken line

A polygon and a subdivided path can use exactly the same concatenation, including when
consecutive subdivision times coincide. For vertices in the open boxes of
trmark 163–186, each point of the polygon can then be joined to the original
path by a segment contained in a single flat patch.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.PathBoxes

noncomputable section

open Metric Set

/-- The path obtained by joining consecutive vertices by straight segments. -/
def brokenLine {n : ℕ} (v : Fin (n + 1) → ℂ) : Path (v 0) (v (Fin.last n)) :=
  Path.concat v (fun i ↦ Path.segment (v i.castSucc) (v i.succ))

private def clockEdge (s t : unitInterval) : Path s t := Path.id.subpath s t

private def clockPath {n : ℕ} (t : Fin (n + 1) → unitInterval) :
    Path (t 0) (t (Fin.last n)) :=
  Path.concat t (fun i ↦ clockEdge (t i.castSucc) (t i.succ))

private theorem track {n : ℕ} (t : Fin (n + 1) → unitInterval) (hm : Monotone t)
    (v : Fin (n + 1) → ℂ) (u : unitInterval) :
    (clockPath t u = t 0 ∧ brokenLine v u = v 0) ∨
    ∃ i : Fin n, clockPath t u ∈ Icc (t i.castSucc) (t i.succ) ∧
      brokenLine v u ∈ segment ℝ (v i.castSucc) (v i.succ) := by
  induction n generalizing u with
  | zero =>
    exact .inl ⟨by rw [clockPath, Path.concat_zero]; rfl,
      by rw [brokenLine, Path.concat_zero]; rfl⟩
  | succ n ih =>
    have clock_succ : clockPath t u = ((clockPath (t ∘ Fin.castSucc)).trans
        (clockEdge (t (Fin.last n).castSucc) (t (Fin.last n).succ))) u :=
      congrArg (fun p : Path (t 0) (t (Fin.last (n + 1))) ↦ p u) (Path.concat_succ t _)
    have line_succ : brokenLine v u = ((brokenLine (v ∘ Fin.castSucc)).trans
        (Path.segment (v (Fin.last n).castSucc) (v (Fin.last n).succ))) u :=
      congrArg (fun p : Path (v 0) (v (Fin.last (n + 1))) ↦ p u) (Path.concat_succ v _)
    rw [clock_succ, line_succ]
    simp only [Path.trans_apply]
    by_cases h : (u : ℝ) ≤ 1 / 2
    · simp only [dite_eq_left h]
      let u' : unitInterval := ⟨2 * u, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨u.2.1, h⟩⟩
      have hmono : Monotone (t ∘ Fin.castSucc) := fun _ _ hab ↦ hm hab
      rcases ih (t ∘ Fin.castSucc) hmono (v ∘ Fin.castSucc) u' with he | ⟨i, ht, hv⟩
      · exact .inl he
      · exact .inr ⟨i.castSucc, ht, hv⟩
    · simp only [dite_eq_right h]
      let i : Fin (n + 1) := Fin.last n
      let u' : unitInterval := ⟨2 * u - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, u.2.2⟩⟩
      refine .inr ⟨i, ?_, ?_⟩
      · have ht : Path.id.subpath (t i.castSucc) (t i.succ) u' ∈
            range (Path.id.subpath (t i.castSucc) (t i.succ)) := mem_range_self u'
        rw [Path.range_subpath_of_le _ _ _ (hm (Fin.castSucc_lt_succ (i := i)).le)] at ht
        obtain ⟨s, hs, hval⟩ := ht
        change (Path.id.subpath (t i.castSucc) (t i.succ)) u' ∈ Icc (t i.castSucc) (t i.succ)
        rw [← hval]
        exact hs
      · rw [← Path.range_segment]
        exact mem_range_self u'

/-- A common clock places the subdivided original path and the broken line in the same step. -/
theorem exists_clock {n : ℕ} [NeZero n] (t : Fin (n + 1) → unitInterval)
    (h0 : t 0 = 0) (h1 : t (Fin.last n) = 1) (hm : Monotone t) (v : Fin (n + 1) → ℂ) :
    ∃ θ : C(unitInterval, unitInterval), θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ u, ∃ i : Fin n, θ u ∈ Set.Icc (t i.castSucc) (t i.succ) ∧
        brokenLine v u ∈ segment ℝ (v i.castSucc) (v i.succ) := by
  refine ⟨(clockPath t).toContinuousMap, (clockPath t).source.trans h0,
    (clockPath t).target.trans h1, fun u ↦ ?_⟩
  rcases track t hm v u with ⟨ht, hv⟩ | he
  · let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hi : i.castSucc = 0 := Fin.ext rfl
    change ∃ i : Fin n, clockPath t u ∈ Icc (t i.castSucc) (t i.succ) ∧
      brokenLine v u ∈ segment ℝ (v i.castSucc) (v i.succ)
    exact ⟨i, by rw [ht, ← hi]; exact left_mem_Icc.mpr (hm (Fin.castSucc_lt_succ (i := i)).le),
      by rw [hv, ← hi]; exact left_mem_segment ℝ _ _⟩
  · exact he

variable {X A : Type} {γ : X → A → unitInterval → ℂ} {U : X → A → Set (Set ℂ)}
    {ε : ℝ} {n : ℕ}

/-- Trmark 163–186. For vertices in the prescribed boxes, a single
endpoint-preserving clock makes each segment from the original path to
the polygon lie in one flat patch. The segment stays in the disk of the current step. -/
theorem segment_in_patch [NeZero n] (b : PathBoxes γ U ε n) (x : X) (a : A)
    {v : Fin (n + 1) → ℂ} (hv : ∀ j, v j ∈ b.region x a j) :
    ∃ θ : C(unitInterval, unitInterval), θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ u, ∃ W ∈ U x a, segment ℝ (γ x a (θ u)) (brokenLine v u) ⊆ W := by
  obtain ⟨θ, h0, h1, hθ⟩ := exists_clock b.t b.first b.last b.mono v
  refine ⟨θ, h0, h1, fun u => ?_⟩
  obtain ⟨i, ht, hs⟩ := hθ u
  obtain ⟨W, hW, hsub⟩ := b.patch x a i
  have hl : v i.castSucc ∈ ball (b.z x a i) (b.r x a i) := by
    simpa using mem_iInter.mp (hv i.castSucc) i
  have hr : v i.succ ∈ ball (b.z x a i) (b.r x a i) := by
    simpa using mem_iInter.mp (hv i.succ) i
  have hc : Convex ℝ (ball (b.z x a i) (b.r x a i)) := convex_ball _ _
  have hγ : γ x a (θ u) ∈ ball (b.z x a i) (b.r x a i) := b.arc x a i ht
  have hp : brokenLine v u ∈ ball (b.z x a i) (b.r x a i) :=
    hc.segment_subset hl hr hs
  refine ⟨W, hW, fun y hy => hsub ?_⟩
  have hy' : y ∈ ball (b.z x a i) (b.r x a i) := hc.segment_subset hγ hp hy
  exact mem_closedBall.mpr (by linarith [mem_ball.mp hy', b.positive x a i])

end

end SectionConjecture.LogBound.TorusCharts.PathBoxes
