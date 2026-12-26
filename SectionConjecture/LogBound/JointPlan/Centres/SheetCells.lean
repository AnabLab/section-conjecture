import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids
import SectionConjecture.LogBound.JointPlan.Centres.Transfer

/-!
# Transferred cells of ordinary sheets

`Proof-ProbeGrids` §3 ("At the stage", blueprint, #2349), for the same representatives of
`trwindow.tex` 118–133: the transfer facts used to compare two ordinary sheets at a stage.

* `GridInputs.Input.viable_cellAt`: a cell that is localized and Maxwell at the sampled index
  transfers to a viable cell;
* `GridInputs.Input.sample_D_div_log`: the sampled directional defect divided by `log u` is the
  defect of the transferred cells divided by `sLog u^*`;
* `GridInputs.rig_good`: the transferred cap is a good temperature.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Active Active.Stage

private local instance : Arena.Facts := Arena.Facts.holds

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule}

/-- `Proof-ProbeGrids` §3 ("At the stage"): if the cell of an ordinary sheet `W` at a site `j` is
localized and Maxwell at an internal index, its transferred cell is viable. -/
theorem Input.viable_cellAt (Q : Input sch) (W : ∀ i, LocalScale (Q.engine i).arena)
    (j : ℤ × ℤ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | (W n j).Localized ∧ (W n j).Maxwell} i →
      (cellAt (Q.sheetAt W i) j).Viable := by
  eventually M =>
  intro i h
  unfold test at h
  unfold cellAt cell Input.sheetAt Roll.Viable
  rw [‡(JointPlan.Centres.star_intCast j.1), ‡(JointPlan.Centres.star_intCast j.2)]
  transfer [h]
  exact h

/-- `Proof-ProbeGrids` §3 ("At the stage"): the sample of a directional defect between the cells
of two ordinary sheets at a site `j`, divided by `log u`, is the defect of the transferred cells
divided by `sLog u^*`. -/
theorem Input.sample_D_div_log (Q : Input sch) (W W' : ∀ i, LocalScale (Q.engine i).arena)
    (j : ℤ × ℤ) (u : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ,
      sample (fun n => ((W n j).D (W' n j)).toReal / Real.log (u n)) i =
        (cellAt (Q.sheetAt W i) j).D (cellAt (Q.sheetAt W' i) j) / sLog (value u i) := by
  eventually M =>
  intro i
  unfold sample cellAt cell Input.sheetAt Roll.D value sLog
  rw [‡(JointPlan.Centres.star_intCast j.1), ‡(JointPlan.Centres.star_intCast j.2)]
  transfer
  rfl

/-- The transferred cap `rig` is a good temperature: its width `1/2` is limited and not
infinitesimal. -/
theorem rig_good : ∀ᵂ M, rig.Good := by
  eventually M =>
  have w := ‡GridRefinement.rig_w
  have a := congrArg trim (show rig.width + rig.width = 1 by rw [w]; norm_num)
  rw [map_add, trim_one] at a
  exact ⟨by linarith, Limited.one.of_le (by rw [w]; norm_num) (by rw [w]; norm_num)⟩

end GridInputs

end
end SectionConjecture.LogBound
