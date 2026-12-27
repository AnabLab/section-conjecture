import SectionConjecture.LogBound.LeafColumns.Phase

/-!
# Physical column gates including exceptional pages

Trwindow 209–221. On each page use the matrix of the constant
phase gate at that page's phase. The uniform event gives limited
cost and flatness by comparison with the varying-phase action.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter Topology HodgeBounds.FourierGates LeafGates

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}

variable {f : (ι → Spin) → Mov X X}

namespace Tracks

variable (h : Tracks F f) (t : ι → Spin)

/-- The matrix of the constant-phase gate on each page, without
discarding any exceptional pages. -/
def diagonal (h : Tracks F f) (t : ι → Spin) : Mov X X where
  mat i := (f (fun _ => t i)).mat i
  back i := (f (fun _ => t i)).back i
  forward i := (f (fun _ => t i)).forward i
  backward i := (f (fun _ => t i)).backward i
  field i := (f (fun _ => t i)).field i
  field' i := (f (fun _ => t i)).field' i
  bounded := by
    obtain ⟨L, hL⟩ := (f t).bounded
    refine ⟨L, ?_⟩
    filter_upwards [h, hL] with i hi hi'
    rw [(hi t).1] at hi'
    exact hi'
  bounded' := by
    obtain ⟨L, hL⟩ := (f t).bounded'
    refine ⟨L, ?_⟩
    filter_upwards [h, hL] with i hi hi'
    rw [(hi t).2.1] at hi'
    exact hi'

theorem flat : (h.diagonal t).Flat := by
  apply Mov.flat_of_det
  filter_upwards [h] with i hi
  change ‖((f fun _ => t i).mat i).det‖ = 1
  rw [← (hi t).1]
  exact (hi t).2.2

variable [OperatorBounds]

/-- An admissible column with the prescribed matrices on every page. -/
def gate : X ⇝ X := (h.diagonal t).toAdmissibleGate (h.flat t)

theorem mat (i : ι) : (h.gate t).mat i = (f fun _ => t i).mat i := rfl

theorem back (i : ι) : (h.gate t).back i = (f fun _ => t i).back i := rfl

/-- The gate runs as the actual varying-phase motion on the cloud. -/
theorem run_gate (x : Hall F.C X) : run (h.gate t) x = (f t).act F.C x := by
  rw [gate, Mov.run_toHatch]
  exact Mov.act_congr (h.mono fun _ hi => (hi t).1.symm) _

end Tracks

end
end SectionConjecture.LogBound.LeafColumns
