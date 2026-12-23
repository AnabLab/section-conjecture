import SectionConjecture.LogBound.ValuedReading.Wires
import SectionConjecture.LogBound.ValuedWindow.Price

/-!
# The finite-place signed price of a scanned program

Lemmas 22.1 and 22.2 (`lem:compile5`, `lem:pivot`).
The whole-register calculation is independent of the window. The
two restored operands are scanned with a common cut. A final transfer
acts on the second present, and the internal price is independent of
that transfer and of both last gates.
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

variable {X : Reg ι} [ValuedLatticeLaws]

/-- Data for the two sealed terms on one wire product at the receiving place. -/
structure Compiled (W : ValuedEnvironment ι) (R : Reg ι) (u v : Term α) where
  /-- Product of the unshifted wires for the scored programs. -/
  bank : ∀ i, Scored.Bank (R i)
  /-- The bank uses sites of mild scaled radius. -/
  mild : W.Mild (fun i => Output.radius (bank i) / W.eps i)
  /-- The original letters on the full register. -/
  V : α → Gate W R
  /-- Bounds from clipping the two expressions. -/
  r : Bool → ℝ
  /-- Original wire point in the finite-place component. -/
  g : ValuedOriginComponent W R
  /-- Both operands are read from this wire product. -/
  hg : plate g (paired W _) = (program u v bank mild V r).wires.lat
  /-- The clipping letter. -/
  o : α
  /-- Its gate is the identity. -/
  ho : V o = Gate.identity W R
  /-- The sealed first expression. -/
  left : u.Sealed o (r false)
  /-- The sealed second expression. -/
  right : v.Sealed o (r true)

/-- The two last gates on the passive factor. -/
def lastGates (T : Bool → Gate W X) : Gates X := fun i b => (T b).matrix i

namespace Compiled

variable (A : Compiled W ((belt P m).prod X) u v) (T : Bool → Gate W X)

/-- The output of the full instruction before selecting the window. -/
def full (b : Bool) (z : Term α) : ValuedOriginComponent W ((belt P m).prod X) :=
  ((T b).passive (belt P m)).act (z.read fun a => (A.V a).act A.g)

/-- The same arithmetic program for all the windows. -/
def family := program u v A.bank A.mild A.V A.r

/-- The literal image under the restored gate at the paired volume scale. -/
theorem represents (b : Bool) (z : Term α) :
    plate (A.full T b z) (paired W _) =
      operand A.family (gates P m (lastGates T)) b z := by
  rw [full, plate_act, evaluate A.hg]
  rfl

variable (Q : Gate W ((rack m).prod X))

/-- The selected pair of subquotients and the two order bounds. -/
def reading : ValuedWindow.Reading u v P :=
  ValuedReading.reading p A.family (lastGates T) Q (A.full T false u) (A.full T true v)
    (A.represents T false u) (A.represents T true v)
    (bounded A.hg A.left A.ho) (bounded A.hg A.right A.ho)

/-- The negative program has no last gates and no transfer. -/
theorem internal (q : ℝ) :
    (A.reading p T Q).minus q = (ValuedWindow.strike (atWindow p A.family) q).minus := rfl

open Topology

/-- Equation (22.2) for the two actual scanned points. -/
theorem signed (q : ℝ) :
    Tendsto (fun i : ι => Output.Family.weight u v P *
      ((A.reading p T Q).plus q i - (ValuedWindow.strike (atWindow p A.family) q).minus i))
      W.U.toFilter (𝓝 (vol (scan p (A.full T false u) ⊔
        shift (Q.act (scan p (A.full T true v))) (-q))
        - vol (scan p (A.full T false u)))) :=
  (A.reading p T Q).difference q

end Compiled

end
end SectionConjecture.LogBound.ValuedReading
