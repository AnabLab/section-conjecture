import SectionConjecture.LogBound.WindowPrice.Gates
import SectionConjecture.LogBound.ValuedOutput.Price

/-!
# Move the finite-place strike through the two registers

Equations (22.1)–(22.2). Apply one shift to the second operand
and to the corresponding copy of the independent bound. The
last gates and the two projectors are fixed throughout.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output (pair)
open Output.Family (weight)
open ValuedOutput Scored
open WindowPrice (Gates gate gate_surj weight_bump)

variable [HasFullValueGroup]

variable {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}

/-- Place the threshold in all second-operand leaf scores and in its
own fill score, independently of the last gates. -/
def strike (S : Family W R u v) (q : ℝ) : Family W R u (v.bump (-q)) where
  bank := S.bank
  T i := {
    V := (S.T i).V
    P := (S.T i).P
    floor := fun b => if b then (S.T i).floor true + -q else (S.T i).floor false }
  mild := S.mild

variable (S : Family W R u v) (q : ℝ)

/-- All leaf occurrences still see the same atoms. -/
theorem strike_series : (strike S q).series = S.series := rfl

/-- The first fill is unchanged. -/
theorem strike_first : (strike S q).base false = S.base false := rfl

variable [ValuedLatticeLaws]

/-- The second expression carries the threshold once, including through
arbitrary joins and meets. -/
theorem strike_operand :
    ((strike S q).series.nested (v.bump (-q))).lat =
      shift (S.series.nested v).lat (-q) := by
  rw [strike_series, Pivot.ValuedSeries.eval, Pivot.ValuedSeries.eval]
  exact Term.interp_bump _ _ _ (fun _ _ => shift_inf ..) (fun _ _ => shift_sup ..)
    (fun _ _ => (shift_shift ..).symm)

/-- The independently generated second fill acquires exactly the same shift. -/
theorem strike_second :
    ((strike S q).base true).lat = shift (S.base true).lat (-q) := by
  rw [Family.base, Family.base, ValuedPresentation.push_lat, ValuedPresentation.push_lat,
    ValuedLattice.shift_eq, ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  exact Eventually.of_forall fun i => (dilation_compₚ ..).symm

end
end SectionConjecture.LogBound.ValuedWindow
