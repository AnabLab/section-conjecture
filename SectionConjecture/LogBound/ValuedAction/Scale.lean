import SectionConjecture.LogBound.ValuedAction.Transfer
import SectionConjecture.LogBound.ValuedPivot.Series
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation

/-!
# Read the valued terms at the normalization of the pair

Lemma 22.1 (`lem:compile5`) and equations (22.1)–(22.3).
The actual input and the present are points at their native bulks.
Move the intermediate presentations to the common paired register,
preserving the literal gate and the two shift conventions.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedAction

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
  [ValuedLatticeLaws]

open Schanuel.Window (belt rack aisle blot)
open ValuedScan (scan cutAt)

variable {P : ℕ} [NeZero P] (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

open Schanuel.Pairing

variable {d : Bulk ι} {α : Type}

/-- A point with the volume units required by the scored arithmetic problem. -/
def plate (x : ValuedOriginComponent W R) (h : W.Fits R.bulk d) :
    ValuedLattice W d R.toFrame := x.val.rescale h

/-- Apply the same matrix at either scale. -/
theorem plate_act (D : Gate W R) (x : ValuedOriginComponent W R) (h : W.Fits R.bulk d) :
    plate (D.act x) h = (plate x h).push R.toFrame D.mat D.onto :=
  ValuedLattice.rescale_push ..

/-- The paired scale respects literal leaf shifts. -/
theorem plate_shift (x : ValuedOriginComponent W R) (s : ℝ) (h : W.Fits R.bulk d) :
    plate (shift x s) h = shift (plate x h) s := ValuedLattice.rescale_shift ..

/-- It suffices to match the atoms that occur in the given instruction. -/
theorem evaluate (S : Pivot.ValuedSeries α W d R.toFrame)
    (x : α → ValuedOriginComponent W R) (h : W.Fits R.bulk d)
    (u : Term α) (ha : ∀ a ∈ u.support, plate (x a) h = (S.atom a).lat) :
    plate (u.read x) h = (S.nested u).lat := by
  rw [Pivot.ValuedSeries.eval]
  exact Term.map_interp (fun z : ValuedOriginComponent W R => plate z h)
    (fun _ _ => ValuedLattice.rescale_inf ..) (fun _ _ => ValuedLattice.rescale_sup ..)
    (fun s z => plate_shift z s h) u ha

/-- A sealed term with an identity letter is below its independent
shifted baseline, before and after changing the bulk. -/
theorem bounded {o : α} {r : ℝ} {u : Term α} (hu : u.Sealed o r)
    {V : α → Gate W R} (ho : V o = Gate.identity W R)
    (x : ValuedOriginComponent W R) (h : W.Fits R.bulk d) :
    plate (u.read fun a => (V a).act x) h ≤ shift (plate x h) r := by
  have k := (hu.strip fun a => (V a).act x).1
  rw [ho, Gate.fixed] at k
  rw [← plate_shift]
  exact ValuedLattice.rescale_mono (Component.val_le.mpr k) h

variable (x : ValuedOriginComponent W ((belt P m).prod R))
  (h : W.Fits ((belt P m).prod R).bulk d)
  (k : W.Fits d ((rack m).prod R).bulk)

/-- Scaling the presentation before taking its subquotient gives the
same present as the native scan. -/
theorem scan_at :
    (scan p x).val =
      (ValuedGain.present (cutAt p m R) (plate x h)).rescale k := by
  rw [ValuedScan.scan_val, plate, ValuedGain.present, ValuedGain.present,
    ← ValuedLattice.rescale_pull, ← ValuedLattice.rescale_push,
    ValuedLattice.rescale_rescale]

/-- The same identity after transferring the second operand's present. -/
theorem transfer_at (Q : Gate W ((rack m).prod R)) :
    (Q.act (scan p x)).val =
      ((ValuedGain.present (cutAt p m R) (plate x h)).push _ Q.mat Q.onto).rescale k := by
  rw [Gate.value, scan_at p x h k, ValuedLattice.rescale_push]

end
end SectionConjecture.LogBound.ValuedAction
