import SectionConjecture.LogBound.WireScan.Repeat
import SectionConjecture.LogBound.ValuedCenter.Natural

/-!
# An arbitrary repeated reference at the finite place

Lemma 22.1 and §22 after the approximation. The reference is
a generator with taps and can have extra columns. The scalar
used to center it can vary across indices of the cloud.
-/

namespace SectionConjecture.LogBound.TapWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Matrix Filter Schanuel.ShiftedLattice
open scoped Classical Kronecker ValuedScan
open Schanuel.Window WireTensor
open ValuedScan (cutAt scan)

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S X : Reg ι} {d : Bulk ι}


/-- Repeat a generator with an origin on the entire unused register. -/
def array (R : Reg ι) (q : Source W X) : Source W (R.prod X) :=
  (Source.origin W R).prod q

variable (q : Source W X) (f : W.Fits (R.prod X).bulk d) (g : W.Fits (S.prod X).bulk d)
    {M : Mats S.toFrame R}

/-- A passive integral change acts at zero cost. This uses the
port action on a general generator, without a dimension condition
on its ports. -/
theorem literal (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1) :
    ((array R q).rep.rescale f).Lit ((array S q).rep.rescale g) (WireScan.extend M X) := by
  refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
  filter_upwards [hm] with i hi
  have h := WireTensor.cost (ValuedColumnCost.atom (W.t i) 0 hi)
    (ValuedColumnCost.one (W.t i) (q.g i).portLayout)
  rw [add_zero] at h
  exact ⟨_, h, WireScan.port (M i) (q.g i)⟩

variable [ValuedLatticeLaws]

/-- Repeat and use a common indexwise scalar for all the registers. -/
def charged (R : Reg ι) (q : Source W X) (s : ι → ℝ) :=
  ValuedCenter.move (array R q).rep.lat s

/-- Common scalar changes commute with the passive map, even
when the two arrays have different lengths. -/
theorem maps (s : ι → ℝ) (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1) :
    ((charged R q s).rescale f).Arrow ((charged S q s).rescale g) (WireScan.extend M X) := by
  have h := (literal q f g hm).lat_arrow
  rw [ValuedPresentation.rescale_lat, ValuedPresentation.rescale_lat] at h
  rw [charged, charged, ValuedCenter.move, ValuedCenter.move, ValuedLattice.rescale_push,
    ValuedLattice.rescale_push, ValuedLattice.push_arrow]
  simp_rw [← dilation_mulₚ]
  exact (ValuedLattice.arrow_push ..).comp h

end
end SectionConjecture.LogBound.TapWindows
