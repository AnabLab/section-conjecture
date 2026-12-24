import SectionConjecture.LogBound.ValuedCenter.Order

/-!
# A canonical representative of volume zero

Section 16 and [S, cloud-templates]. The centering uses the
finite logarithmic volumes at the native bulk. Their values may
be unbounded. The answer is independent of the presentation.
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


/-- Negative normalized volume of the chosen presentation,
calculated before applying the ultrafilter. -/
def correction (p : ValuedPresentation W R.bulk R) (i : ι) : ℝ :=
  -(p.pp i).volₚ (W.bell i)

/-- Canonical volume-zero representative of a register lattice. -/
def center (x : ValuedRegisterLattice W R) : ValuedRegisterLattice W R :=
  move x (correction x.rep)

/-- The indexwise correction cancels the whole volume germ. -/
theorem cancel (p : ValuedPresentation W R.bulk R) :
    vol (move p.lat (correction p)) = 0 := by
  unfold correction
  rw [volume, vol_floor_latₚ, trim_neg, add_neg_cancel]

/-- The centered lattice has volume zero. -/
theorem zero (x : ValuedRegisterLattice W R) : vol (center x) = 0 := by
  simpa only [center, ValuedLattice.rep_lat] using cancel x.rep

/-- Characterization without reference to a choice of presentation. -/
theorem eq_center (x : ValuedRegisterLattice W R) {s : ι → ℝ}
    (h : vol (move x s) = 0) : move x s = center x :=
  unique x (h.trans (zero x).symm)

/-- On any presentation the same result is obtained by using
its own finite logarithmic volumes. -/
theorem present (p : ValuedPresentation W R.bulk R) :
    move p.lat (correction p) = center p.lat :=
  eq_center _ (cancel p)

/-- Changing all scores by arbitrary scalar offsets has no effect. -/
theorem independent (x : ValuedRegisterLattice W R) (s : ι → ℝ) :
    center (move x s) = center x := by
  unfold center
  rw [twice]
  apply eq_center
  rw [← twice]
  exact zero _

end
end SectionConjecture.LogBound.ValuedCenter
