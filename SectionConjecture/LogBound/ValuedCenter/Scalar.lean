import SectionConjecture.LogBound.ValuedAction.Builders

/-!
# Dilations of the receiving lattice before the cloud limit

Sections 16 and 21, [S, cloud-templates]. A logarithmic volume
correction can grow with the number of replicas. Multiply by a
scalar determined separately at each index, even when there is
no single real shift representing it.
-/

namespace SectionConjecture.LogBound.ValuedCenter

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {d : Bulk ι} {X Y : Frame ι} {R : Reg ι}
    [ValuedLatticeLaws]


/-- Scalar correction of logarithmic size s i, at each index i. -/
def move (x : ValuedLattice W d X) (s : ι → ℝ) : ValuedLattice W d X :=
  x.push X _ (fun i => Surj.dilationₚ (W.t i) (s i) (X i))

/-- A constant correction is the usual real shift. -/
theorem constant (x : ValuedLattice W d X) (s : ℝ) :
    move x (fun _ => s) = shift x s := rfl

/-- Successive corrections add pointwise. -/
theorem twice (x : ValuedLattice W d X) (s t : ι → ℝ) :
    move (move x s) t = move x (s+t) := by
  rw [move, move, move, ValuedLattice.push_push]
  exact ValuedLattice.push_congr x (.of_forall fun _ => dilation_compₚ ..)

/-- Scalar correction commutes with all surjective families,
even before restricting to the metric component. -/
theorem push (x : ValuedLattice W d X) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ι → ℝ) :
    (move x s).push Y M h = move (x.push Y M h) s := by
  rw [move, move, ValuedLattice.push_push, ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  exact .of_forall fun _ => (dilation_mulₚ ..).symm

/-- On a register of native bulk the volume increases by
the class of the full sequence of logarithmic corrections. -/
theorem volume (x : ValuedRegisterLattice W R) (s : ι → ℝ) :
    vol (move x s) = vol x + trim W.U s := by
  rw [move, ValuedLattice.vol_gl]
  congr 1
  apply trim_congr
  refine .of_forall fun i => ?_
  rw [dilationₚ, det_smul, det_one, mul_one, map_pow, Real.log_pow,
    HasFullValueGroup.ν_exp, Real.log_exp, mul_comm _ (s i / W.t i),
    ← mul_assoc, mul_div_cancel₀ _ (W.t_pos i).ne']
  exact mul_div_cancel_right₀ _ (R.dim_pos i).ne'

end
end SectionConjecture.LogBound.ValuedCenter
