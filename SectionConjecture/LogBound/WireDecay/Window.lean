import SectionConjecture.LogBound.WireDecay.Chain
import SectionConjecture.LogBound.WireDecay.Wire
import SectionConjecture.LogBound.WireScan.Interval

/-!
# A uniform finite-place tail law on the actual readings

Lemma 22.1 (`lem:compile5`). The same numerical constants
suffice at every window, with either order of the operands.
They are independent of the selected lifts, the passive register
and the number of frequency coordinates.
-/

open Matrix

namespace SectionConjecture.LogBound.WireDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Volume (Decay)
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan


variable {L C H K : ℝ}

variable [HasFullValueGroup] [ValuedLatticeLaws] {α : Type} {u v : Term α}

/-- Both directed tail inequalities, for a single realized window. -/
def Covered (a : Decay) (L : ℝ) {p : ℝ} (z : ValuedWindow.Reading u v p) : Prop :=
  a.Controls L z.x z.y ∧ a.Controls L z.y z.x

variable {ι : Type} {W : ValuedEnvironment ι}
  {X : Reg ι} {P : ℕ} [NeZero P] (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)] {G : Product W X}
  {V : α → Gate W ((belt P m).prod X)} {r : Bool → ℝ} {o : α}
  {T : Bool → Gate W X} {Q : Gate W ((rack m).prod X)} {a b d : ℝ}

/-- Apply the five-link comparison to the actual two operands.
Only the rate, clipping and scaled norm bounds need to be supplied. -/
theorem window (hL : 0 < L) (hC : 0 < C) (h : Rate G (L * C))
    (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true)) (ho : V o = Gate.identity W _)
    (hr : ∀ i, r i ≤ L * H) (ht : Within (T false) a) (ht' : Within (T true) b)
    (hq : Within Q d) (hk : a + (d + b) ≤ L * K) :
    Covered (decay hC H K) L ((WireScan.compile h.plays hu hv ho).reading p T Q) := by
  exact both hL hC (h.repeatOn (rack m))
    ((WireScan.left p h.plays hu hv ho T Q).mono (hr false))
    ((WireScan.right p h.plays hu hv ho T Q).mono (hr true))
    ((link (ht.passive (rack m)) (ht'.passive (rack m)) hq).mono hk)

/-- The two tail tests on a list in which the underlying valued
cloud can even vary with the label. -/
theorem controlled {n : ℕ} {q : ℝ} {z : Fin n → ValuedWindow.Reading u v q}
    {D : Decay} (hn : 0 < n) (hL : 0 < L) (hz : ∀ i, Covered D L (z i)) :
    (ValuedWindow.operands z hn hL).Controlled D ∧
      (ValuedWindow.operands z hn hL).reverse.Controlled D :=
  ⟨fun i => (hz i).1, fun i => (hz i).2⟩

end
end SectionConjecture.LogBound.WireDecay
