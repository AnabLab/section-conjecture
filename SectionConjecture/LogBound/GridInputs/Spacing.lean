import SectionConjecture.LogBound.GridInputs.Assembly
import SectionConjecture.LogBound.GridInputs.PathSweep
import SectionConjecture.LogBound.GridOrientations.Defect

/-!
# Spacing along the sliced path

[A, §G.6]. The conservation law (G3) propagates the shifted defects
of the distinguished edge along the sliced path, so consecutive
vertices are at defect `T` in both directions and at squared
distance `2T²`.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩
private local instance : Vec.Meter := Vec.Meter.holds

/-- [A, §G.6, lines 13041–13047], with (G3) (`eq:G3`, line 12758),
(D7) (`eq:D7`, line 8428) and the diamond formulas of Sections D.8
(`sec:D8`, line 8408) and F.8 (`sec:F8`, line 11139).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval of width `T`,
whose slices at positions 0 and 1 are the activations. Then every
consecutive pair has `D(a,b) = D(b,a) = T` and `d(a,b)² = 2T²` in
macroscopic units. -/
theorem spacing : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj → (x 1).obj = (a.plus c.t).obj →
      ∀ j : ℤ, (x j).obj.D (x (j + 1)).obj = algebraMap ℝ _ c.t.width ∧
        (x (j + 1)).obj.D (x j).obj = algebraMap ℝ _ c.t.width ∧
        (x j).obj.sq (x (j + 1)).obj = algebraMap ℝ _ (2 * c.t.width ^ 2) := by
  refine .of_forall fun C Z a _ ht _ c x hx h0 h1 j => ?_
  let _ : ∀ i, (Z.B.arena i).Spry := fun i => inferInstanceAs (Z.fuel i).A.Spry
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have hs := Soil.of_trace ht.trace
  have sw := inSitu_sweepable (fun i => one_le_two.trans (Z.large i)) hx
  have hd := ht.diamond c.t (sub_pos.mpr c.width)
  -- (G3) carries both shifted defects of the edge at `j` to the edge at `0`.
  have fw {s : ℝ} (h : 0 ≤ s) :
      (x j).obj.Dshift s (x (j + 1)).obj = (x 0).obj.Dshift s (x 1).obj :=
    Dshift_along hP hs (y := fun j => x (j + 1)) sw (fun j => sw (j + 1)) h j
  have bw {s : ℝ} (h : 0 ≤ s) :
      (x (j + 1)).obj.Dshift s (x j).obj = (x 1).obj.Dshift s (x 0).obj :=
    Dshift_along hP hs (x := fun j => x (j + 1)) (fun j => sw (j + 1)) sw h j
  -- The edge at `0` is the activation diamond.
  have d0 : (x 0).obj.D (x 1).obj = algebraMap ℝ _ c.t.width := by rw [h0, h1]; exact hd.D'
  have d1 : (x 1).obj.D (x 0).obj = algebraMap ℝ _ c.t.width := by rw [h0, h1]; exact hd.D
  have q : (x 0).obj.sq (x 1).obj = algebraMap ℝ _ (2 * c.t.width ^ 2) := by
    rw [h0, h1]; exact hd.sq
  have e1 : (x j).obj.D (x (j + 1)).obj = algebraMap ℝ _ c.t.width := (fw le_rfl).trans d0
  have e2 : (x (j + 1)).obj.D (x j).obj = algebraMap ℝ _ c.t.width := (bw le_rfl).trans d1
  -- (D7) reads the squared distance off the two shifted defects.
  have loc {u v : ComplexBand Z.B c.t Unit} (hu : u.D v = algebraMap ℝ _ c.t.width)
      (hv : v.D u = algebraMap ℝ _ c.t.width) : u.Local v :=
    ⟨c.t.width + c.t.width, le_of_eq (by rw [hu, hv, map_add])⟩
  refine ⟨e1, e2, ?_⟩
  rw [(GridOrientations.integral _ _ (loc e1 e2)).2.2, ← q,
    (GridOrientations.integral _ _ (loc d0 d1)).2.2]
  apply congrArg (algebraMap ℝ _)
  apply congrArg (fun r : ℝ => 2 * r)
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le c.t.width_nonneg]
  intro s hs
  simp only [fw hs.1, bw hs.1]

end

end SectionConjecture.LogBound.GridInputs
