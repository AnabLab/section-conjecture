import SectionConjecture.LogBound.ValuedCenter.Scalar

/-!
# Order and uniqueness of the centering correction

Sections 16 and 21, [S, cloud-templates]. Two translates of
the same point are comparable along the ultrafilter. In particular
equality of their volumes forces equality as lattices.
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


/-- Entries off the ultrafilter are immaterial. -/
theorem congruent (x : ValuedLattice W d X) {s t : ι → ℝ}
    (h : ∀ᶠ i in W.U, s i = t i) : move x s = move x t := by
  apply ValuedLattice.push_congr
  filter_upwards [h] with i hi
  rw [hi]

/-- A contraction at each finite place gives an inequality in
the lattice. The exponent need not have a lower bound. -/
theorem contract (x : ValuedLattice W d X) {s : ι → ℝ}
    (h : ∀ i, s i ≤ 0) : move x s ≤ x := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  apply ValuedLattice.push_le.mpr
  apply ValuedPresentation.Lit.lat_arrow
  apply ValuedArrowLaws.laws.scalar
  intro i
  rw [HasFullValueGroup.ν_exp, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (h i) (W.t_pos i).le

/-- Compare corrections directly on the cloud sequence. -/
theorem mono (x : ValuedLattice W d X) {s t : ι → ℝ}
    (h : ∀ᶠ i in W.U, s i ≤ t i) : move x s ≤ move x t := by
  let c : ι → ℝ := fun i => min (s i - t i) 0
  refine le_trans ?_ (contract (move x t) (s := c) fun i => min_le_right ..)
  rw [twice]
  apply le_of_eq
  apply congruent
  filter_upwards [h] with i hi
  simp only [Pi.add_apply, c, min_eq_left (sub_nonpos.mpr hi)]
  abel

/-- Equality of volumes of two translates is enough, including
when the two scalar corrections are not termwise equal. -/
theorem unique (x : ValuedLattice W d X) {s t : ι → ℝ}
    (h : vol (move x s) = vol (move x t)) : move x s = move x t := by
  have he : ∀ᶠ i in W.U, s i ≤ t i ∨ t i ≤ s i := .of_forall fun i => le_total (s i) (t i)
  rcases Ultrafilter.eventually_or.mp he with hv|hv
  · exact eq_of_le_of_vol (mono x hv) h.ge
  · exact (eq_of_le_of_vol (mono x hv) h.le).symm

end
end SectionConjecture.LogBound.ValuedCenter
