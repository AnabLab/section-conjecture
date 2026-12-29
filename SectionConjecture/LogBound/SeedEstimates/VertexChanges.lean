import SectionConjecture.LogBound.SeedEstimates.CuspLifts
import SectionConjecture.LogBound.SeedEstimates.PeriodTour
import SectionConjecture.LogBound.PadicMatch.Compare

/-!
# Align the analytic lift with a prescribed arithmetic sheet

Trmark 154–216, trcal 207–233. The lifted half-plane may see only
one component. Compare evaluations on each fibre of the whole torsor
using the original passive arguments and the original issued sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (wet : w.Wet) (θ : Spin)

local notation "δ" => evalMarkings σ (w.palette θ) (wet θ)

/-- The base is the horizontal base also for the literal two phases. -/
theorem eval_base (j : Fin (w.r.n + 1)) :
    (δ j).comp (Jet.origin w.S.C w.M.F) = foot wet (θ true) := by
  have h : pair (θ true) (θ false) = θ := by funext i; cases i <;> rfl
  rw [← lift_base wet (θ true) (θ false) j]
  exact congrArg (fun q => (evalMarkings σ (w.palette q) (wet q) j).comp
    (Jet.origin w.S.C w.M.F)) h.symm

/-- Closure of the formal marking gives equality of evaluated
sheets including the chosen root, not just of their line coordinates. -/
theorem eval_closed (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1) :
    δ (Fin.last w.r.n) = δ 0 := by
  apply RingHom.ext
  intro f
  simp only [evalMarkings_apply, marks, substMarking_apply, closed]

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}

/-- Choose all changes from the preassigned arithmetic evaluations.
At each vertex where the sheet already agrees the change is trivial. -/
theorem vertex_changes (m : MarkedLine w.M p b)
    (y : Fin (w.r.n + 1) → ℍ) (base : m.base = foot wet (θ true))
    (coord : ∀ j, δ j (Jet.coord w.S.C w.M.F) = (p (y j)).val) :
    ∃ g : Fin (w.r.n + 1) → w.M.G, ∀ j,
      w.M.F.push (g j) (m.β (y j)) = δ j ∧
      (∀ h, w.M.F.push h (m.β (y j)) = δ j → h = g j) ∧
      (m.β (y j) = δ j → g j = 1) := by
  have one (j : Fin (w.r.n + 1)) :
      ∃! h, w.M.F.push h (m.β (y j)) = δ j :=
    PadicMatch.existsUnique_push_eq w.M (fun f => RingHom.congr_fun
      ((m.fixed (y j)).trans (base.trans (eval_base wet θ j).symm)) f)
      ((m.coord (y j)).trans (coord j).symm)
  choose g hg using fun j => (one j).exists
  refine ⟨g, fun j => ⟨hg j, fun _ h => (one j).unique h (hg j), fun h => ?_⟩⟩
  exact (one j).unique (hg j) ((Torsor.push_one _ _).trans h)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
