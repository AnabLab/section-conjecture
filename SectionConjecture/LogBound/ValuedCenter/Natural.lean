import SectionConjecture.LogBound.ValuedCenter.Normalize

/-!
# Compatibility of centering with relabelling and stabilizers

Lemmas 21.4–21.5 (`lem:permfix`, `lem:fixD`). The
normalizations at the two markings may use different scalar
sequences. Relabelling gives the same canonical point because
the permutation matrices have determinant of absolute value one.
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


variable (x : ValuedRegisterLattice W R)

/-- Any determinant of absolute value one preserves the
volume-zero representative. -/
theorem natural (M : Mats R.toFrame R) (h : ∀ i, Surj (M i))
    (hm : ∀ᶠ i in W.U, ν (M i).det = 1) :
    (center x).push R.toFrame M h = center (x.push R.toFrame M h) := by
  rw [center, push]
  apply eq_center
  rw [← push, ValuedLattice.vol_gl, show vol (move x (correction x.rep)) = 0 from zero x,
    zero_add]
  apply trim_zero
  apply tendsto_const_nhds.congr'
  filter_upwards [hm] with i hi
  simp [hi]

/-- Change the names of the input labels at every cloud index. -/
theorem rename (f : ∀ i, Equiv.Perm (R i)) :
    let g := ValuedAction.Gate.perm W R f
    (center x).push R.toFrame g.mat g.onto = center (x.push R.toFrame g.mat g.onto) := by
  intro g
  apply natural
  refine .of_forall fun i => ?_
  change ν ((f i).pmat ℂ).det = 1
  rw [Equiv.det_pmat]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (f i)) with h|h <;> simp [h]

/-- Even a stabilizer without a prescribed determinant fixes
the representative after subtracting the volume. -/
theorem fixed {M : Mats R.toFrame R} {h : ∀ i, Surj (M i)}
    (hx : x.push R.toFrame M h = x) :
    (center x).push R.toFrame M h = center x := by
  rw [center, push, hx]

end
end SectionConjecture.LogBound.ValuedCenter
