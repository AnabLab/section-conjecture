import SectionConjecture.LogBound.ValuedReading.Reading
import SectionConjecture.LogBound.ScanReading.Wires

/-!
# Letter gates on the valued generator

Lemma 22.1 (`lem:compile5`) and equation (22.1). One wire
product supplies the arguments for both programs and the two
independent bounds. The clipped expression needs just one identity
letter, which also fixes the scaled generator.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open Filter ValuedAction
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open ValuedWindow (operand Aligned)
open ScanReading (gates fills intertwine half scaling)
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι α : Type} {W : ValuedEnvironment ι}
  {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P) {m : ι → ℕ} [∀ i, NeZero (m i)]

variable {R : Reg ι}

/-- The unstruck program, before the per-window fill. -/
def program (u v : Term α) (B : ∀ i, Scored.Bank (R i))
    (hm : W.Mild (fun i => Output.radius (B i) / W.eps i))
    (V : α → Gate W R) (r : Bool → ℝ) : ValuedOutput.Family W R u v where
  bank := B
  T i := { V := fun a => (V a).matrix i, P := 0, floor := r }
  mild := hm

variable (B : ∀ i, Scored.Bank (R i))
  (hm : W.Mild (fun i => Output.radius (B i) / W.eps i))
  (V : α → Gate W R) (r : Bool → ℝ)

/-- Before the shifts, a letter acts on the original generator. -/
theorem atom (u v : Term α) (a : α) :
    (program u v B hm V r).series.atom a =
      (program u v B hm V r).wires.push R.toFrame (V a).mat (V a).onto := by
  apply ValuedPresentation.ext
  intro i
  exact (ScanReading.generation (B i).W.gen ((V a).mat i) ((V a).onto i)).symm

/-- The independent wire product has just the baseline shift. -/
theorem floor (u v : Term α) (b : Bool) :
    (program u v B hm V r).base b = (program u v B hm V r).wires.shift (r b) := rfl

variable [ValuedLatticeLaws] {B hm V r} {g : ValuedOriginComponent W R}

/-- All nested programs are evaluated on the same full point. -/
theorem evaluate
    (hg : plate g (paired W _) = (program u v B hm V r).wires.lat) (z : Term α) :
    plate (z.read (fun a => (V a).act g)) (paired W _) =
      ((program u v B hm V r).series.nested z).lat := by
  apply ValuedAction.evaluate
  intro a _
  rw [plate_act, hg, atom, ValuedPresentation.push_lat]

/-- Clipping proves the order relation required by the signed identity. -/
theorem bounded
    (hg : plate g (paired W _) = (program u v B hm V r).wires.lat)
    {b : Bool} {o : α} {z : Term α} (hz : z.Sealed o (r b))
    (ho : V o = Gate.identity W R) :
    ((program u v B hm V r).series.nested z).lat ≤
      ((program u v B hm V r).base b).lat := by
  have h := ValuedAction.bounded hz ho g (paired W _)
  rw [evaluate hg, hg] at h
  rw [floor, ValuedPresentation.shift_lat]
  exact h

end
end SectionConjecture.LogBound.ValuedReading
