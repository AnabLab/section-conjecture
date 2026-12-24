import SectionConjecture.LogBound.GatedTrees.Pair
import SectionConjecture.LogBound.WireDecay.Window
import SectionConjecture.LogBound.WindowErrors.Local

/-!
# Compiling the pair in the finite-place component

Lemma 22.1 (`lem:compile5`). Use the product in the initial
wire presentation both for the raw geometric approximation and
for the tail control of the window after the three final gates.
The idle registers incur no change of rate.
-/

namespace SectionConjecture.LogBound.GatedTrees

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis
open SignalTerms Volume
open WireDecay (Bound)

variable {α : Type} {R C K H ζ : ℝ} {N : ℕ}


open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.Window (belt rack)
open ValuedAction ValuedReading WireDecay
open scoped ValuedScan
variable [HasFullValueGroup] [ValuedLatticeLaws]
    {ι : Type} {W : ValuedEnvironment ι}
    {X : Reg ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {hC : 0 < C} {G : Product W X}
    (B : Pair α hC K ζ) (hR : 0 < R) (h : Rate G (R * C))
    (V : α → Gate W ((belt P m).prod X)) (ho : V B.o = Gate.identity W _)

/-- Compile the two trees with the specified wire presentations
before any window or transfer has been chosen. -/
def localCode : Compiled W ((belt P m).prod X) (B.term R false) (B.term R true) :=
  WireScan.compile h.plays (B.sealed hR false) (B.sealed hR true) ho

private theorem catAt (W : ValuedEnvironment ι) (Y : Reg ι) :
    CAT.Space (ValuedOriginComponent W Y) := inferInstance

local instance : CAT.Space (ValuedOriginComponent W ((belt P m).prod X)) := catAt W _

/-- The error bound on the full frequency register of one marking. -/
theorem local_error (hv : ∀ i, Within (V i) (R * K)) (j : Bool) :
    let A := localCode B hR h V ho
    let f := fun i => (A.V i).act A.g
    dist ((B.term R j).read f) ((B.tree j).value f) ≤ R * ζ := by
  let k := h.repeatOn (belt P m)
  let O := valuedComponentOrigin W ((belt P m).prod X)
  exact gated (X := ValuedOriginComponent W ((belt P m).prod X))
    B.b (B.tree j) B.o (fun i => (V i).act (Product.repeatOn (belt P m) h.plays))
    O (fun i => (V i).act O)
    hR (B.cost j) (fun i => k.inward.act (V i)) (fun i => k.outward.act (V i))
    (by rw [ho, Gate.fixed]) (fun i => (hv i).strip)

variable (T : Bool → Gate W X) (Q : Fin P → Gate W ((rack m).prod X))

/-- Attach the two last gates and the chosen transfer per window. -/
def localRow : WindowErrors.Local (B.term R false) (B.term R true) P where
  ι := ι
  W := W
  X := X
  m := m
  A := localCode B hR h V ho
  T := T
  Q := Q

/-- Tail control for every actual forward reading. The common law
is independent of the frequency count and of the gate family. -/
theorem local_tail {a b d L : ℝ} (ht : Within (T false) a)
    (ht' : Within (T true) b) (hq : ∀ i, Within (Q i) d)
    (hk : a + (d + b) ≤ R * L) (i : Fin P) :
    Covered (decay hC B.width L) R ((localRow B hR h V ho T Q).entry i).forward :=
  window i hR hC h (B.sealed hR false) (B.sealed hR true) ho (B.cap hR)
    ht ht' (hq i) hk

end
end SectionConjecture.LogBound.GatedTrees
