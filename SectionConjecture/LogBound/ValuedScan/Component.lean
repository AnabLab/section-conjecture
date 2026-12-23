import SectionConjecture.LogBound.ValuedScan.Origin

/-!
# Valued subquotients as honest points of the origin component

Equations (21.4) and (22.1) at the finite place.
The contraction inequalities of [S] preserve the integrable
majorants in each direction. Changing volume units multiplies
such a majorant by the fixed dimension ratio.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical Kronecker

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

open MeasureTheory

variable {e : Bulk ι} {x y : ValuedLattice W d X}

/-- The directed call of the present is bounded by that of the whole operand. -/
theorem call_le (c : Cut X Y A) (x y : ValuedLattice W d X) (s : ℝ) :
    call (ValuedGain.present c x) (ValuedGain.present c y) s ≤ call x y s :=
  (ValuedLattice.call_push ..).trans (ValuedLattice.call_pull ..)

/-- Square integrability in one direction passes to the present,
including the change of normalization. -/
theorem thin (c : Cut X Y A) (p : W.Fits d e) (h : Thin x y) :
    Thin ((ValuedGain.present c x).rescale p) ((ValuedGain.present c y).rescale p) := by
  obtain ⟨f, hf, b⟩ := h
  exact ⟨_, hf.mul_const _, fun s hs =>
    ValuedLattice.call_rescale_le p ((call_le c x y s).trans (b s hs))⟩

variable {R S T : Reg ι} (c : Cut R.toFrame S.toFrame T.toFrame)
  (h : Integral (W := W) c) (p : W.Fits R.bulk T.bulk)

include h in
/-- A split integral cut takes the origin to the origin after rescaling. -/
theorem base :
    (ValuedGain.present c (originₚ W R)).rescale p = originₚ W T := by
  rw [present_origin c h, ValuedLattice.rescale_rescale, ValuedLattice.rescale_self]

include h in
/-- The two tails needed for the point in the component at the present. -/
theorem same (z : ValuedOriginComponent W R) :
    Same (originₚ W T) ((ValuedGain.present c z.val).rescale p) := by
  rw [← base c h p]
  exact ⟨thin c p z.same.1, thin c p z.same.2⟩

/-- Take the actual subquotient of a point, with no condition on its
distance to the origin beyond component membership. -/
def extract (z : ValuedOriginComponent W R) : ValuedOriginComponent W T :=
  ⟨(ValuedGain.present c z.val).rescale p, same c h p z⟩

/-- This definition retains the chosen lattice representative. -/
theorem value (z : ValuedOriginComponent W R) :
    (extract c h p z).val = (ValuedGain.present c z.val).rescale p := rfl

/-- Exact normalization on unused coordinates. -/
theorem extract_origin :
    extract c h p (valuedComponentOrigin W R) = valuedComponentOrigin W T :=
  Component.ext (base c h p)

end
end SectionConjecture.LogBound.ValuedScan
