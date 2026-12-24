import SectionConjecture.LogBound.GatedTrees.Pair
import SectionConjecture.LogBound.ArchDecay.Window
import SectionConjecture.LogBound.WindowErrors.Arch

/-!
# Compiling the same pair at the complex place

Lemma 22.1 (`lem:compile5`). With the same tree of block
operators, use the complex origin and the complex transport
of exponential estimates. The passive factor costs no additional
rate. The transfer may depend on the window.
-/

namespace SectionConjecture.LogBound.GatedTrees

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis
open SignalTerms Volume
open WireDecay (Bound)

variable {α : Type} {R C K H ζ : ℝ} {N : ℕ}


open Schanuel.Window Schanuel.Circuit
open Circuit.LatticeAction
open ArchDecay ScanReading
open WireDecay (decay)
open scoped Kronecker Classical

variable [Presentation.Sound] [HasCellAction] [HasInterchange]
    {ι : Type} {W : Env ι}
    {X : ThermalReg W.thermalScale} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {hC : 0 < C} {G : Product W X}
    (B : Pair α hC K ζ) (hR : 0 < R) (h : Rate G (R * C))
    (V : α → (beltP P m ◇ X) ⇝ (beltP P m ◇ X)) (ho : V B.o = idG)

/-- Fix the archimedean instruction on the entire array. -/
def archCode : Compiled W (beltP P m ◇ X) (B.term R false) (B.term R true) :=
  ((Product.origin W (beltP P m)).prod G).compile (B.sealed hR false) (B.sealed hR true) ho

include h in
/-- Full-array approximation at the complex place. -/
theorem arch_error (hv : ∀ i, Within (V i) (R * K)) (j : Bool) :
    let A := archCode (G := G) B hR V ho
    let f := fun i => (A.V i).enter A.g
    dist ((B.term R j).read f) ((B.tree j).value f) ≤ R * ζ := by
  let k := h.passive (beltP P m)
  let O := cellO W (beltP P m ◇ X)
  exact gated (X := Cell W (beltP P m ◇ X))
    B.b (B.tree j) B.o (fun i => (V i).enter (((Product.origin W (beltP P m)).prod G).x))
    O (fun i => (V i).enter O) hR (B.cost j) (fun i => transport k.inward (V i))
    (fun i => transport k.outward (V i)) (by rw [ho, ScanReading.identity])
    (fun i => (hv i).strip)

variable (T : Bool → X ⇝ X) (Q : Fin P → (rackP m ◇ X) ⇝ (rackP m ◇ X))

/-- Restore the two last gates and the transfer at each window. -/
def archRow : WindowErrors.Arch (B.term R false) (B.term R true) P where
  ι := ι
  W := W
  X := X
  m := m
  A := archCode (G := G) B hR V ho
  T := T
  Q := Q

include h in
/-- The same post-scan law as for the finite-place reading. -/
theorem arch_tail {a b d L : ℝ} (ht : Within (T false) a)
    (ht' : Within (T true) b) (hq : ∀ i, Within (Q i) d)
    (hk : a + (d + b) ≤ R * L) (i : Fin P) :
    Covered (decay hC B.width L) R ((archRow (G := G) B hR V ho T Q).entry i).forward :=
  window i hR hC h (B.sealed hR false) (B.sealed hR true) ho (B.cap hR)
    ht ht' (hq i) hk

end
end SectionConjecture.LogBound.GatedTrees
