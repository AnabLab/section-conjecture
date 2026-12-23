import SectionConjecture.LogBound.WireBound.Estimate

/-!
# Integrable tails for two finite-place wires

The metric component required in (21.4) and (22.1).
The estimate is uniform before passing to the ultrafilter. We use
the same offset in both directions, each time at the temperature
of the unshifted input.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]


open MeasureTheory Set

omit [HasFullValueGroup] in
/-- At fixed offset the dependence on the strike is exponential. -/
theorem integrable {h : ℝ} (hh : 0 < h) (C : ℝ) :
    IntegrableOn (majorant h C) (Ioi 0) := by
  have e : majorant h C = fun s =>
      Real.exp (-(4 * h)⁻¹ * s) * (4 * h * Real.exp (C / (2 * h) / (4 * h))) := by
    ext s
    rw [majorant, sub_eq_add_neg, add_div, Real.exp_add, neg_mul, inv_mul_eq_div, neg_div]
    ring
  rw [e]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0).mul_const _

variable {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι} {a b : ι → ℝ}
  (ha : W.Mild (fun i => |a i| / W.eps i)) (hb : W.Mild (fun i => |b i| / W.eps i))

/-- One varying wire at the original register bulk. -/
def source (R : Reg ι) (a : ι → ℝ) (ha : W.Mild (fun i => |a i| / W.eps i)) :
    Source W R where
  g i := Gen.wire (a i) (R i)
  rad := ha.of_le fun i =>
    div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le

variable [ValuedLatticeLaws]

/-- The unshifted wire contributes zero at every index. -/
theorem volume (R : Reg ι) : vol (source R a ha).rep.lat = 0 := by
  rw [Source.volume]
  apply trim_zero
  simp only [source, Gen.vol_wireₚ]
  exact tendsto_const_nhds

/-- Bound the actual directed call on the two limiting lattices. -/
theorem calls {h C : ℝ} (hh : 0 < h)
    (ht : ∀ᶠ i in W.U, |a i| ≤ h ∧ |b i| ≤ h ∧
      (a i - b i) ^ 2 * Real.log (R.dim i) ≤ C) (s : ℝ) :
    call (source R a ha).rep.lat (source R b hb).rep.lat s ≤ liftH (majorant h C s) := by
  rw [call_eq_gap, gap, volume, sub_zero, ← Source.join_lat, Source.volume, liftH_ht,
    ← trim_tendsto_iff.mpr (tendsto_const_nhds (x := majorant h C s))]
  apply trim_mono
  filter_upwards [ht] with i hi
  exact finite (R i) (W.bell i) hh hi.1 hi.2.1 hi.2.2 s

/-- The two single wires belong to the same metric component. -/
theorem same {h C : ℝ} (hh : 0 < h)
    (ht : ∀ᶠ i in W.U, |a i| ≤ h ∧ |b i| ≤ h ∧
      (a i - b i) ^ 2 * Real.log (R.dim i) ≤ C) :
    Same (source R a ha).rep.lat (source R b hb).rep.lat := by
  refine ⟨⟨_, integrable hh C, fun s _ => calls ha hb hh ht s⟩,
    ⟨_, integrable hh C, fun s _ => calls hb ha hh ?_ s⟩⟩
  filter_upwards [ht] with i hi
  exact ⟨hi.2.1, hi.1, by rw [sub_sq_comm]; exact hi.2.2⟩

end
end SectionConjecture.LogBound.WireBound
