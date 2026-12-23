import SectionConjecture.LogBound.WireDecay.Gates
import SectionConjecture.LogBound.WireDecay.Tensor

/-!
# A common bound for both tails of a clipped comparison

Lemma 22.1 (`lem:compile5`), after restoring the last gates.
The two clipped links and the change between the two images
of the origin have bounded support. The remaining two links
are images of the wire bound.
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

/-- C is the wire bound, H the clipping width, K the scaled bound
between the images of the origin, all in signal units. -/
def decay (hC : 0 < C) (H K : ℝ) : Decay :=
  let w := Decay.exponential hC
  ((Decay.strip H).join ((w.join (Decay.strip K)).join w)).join (Decay.strip H)

section

variable {X : Type*} [Lattice X] [Book X] [Light X] {x y b c i j : X}

/-- Concatenate the five directed estimates. -/
theorem chain (hL : 0 < L) (hC : 0 < C)
    (hx : Strip x b (L * H)) (hy : Strip y c (L * H))
    (hi : Bound (L * C) b i) (hj : Bound (L * C) j c) (hk : Strip i j (L * K)) :
    (decay hC H K).Controls L x y :=
  ((Decay.of_le hL hx.2).trans
    (Decay.gate hL (hi.controls hL hC) hk.2 (hj.controls hL hC)) hL).trans
      (Decay.of_le hL hy.1) hL

end

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R : Reg ι} [ValuedLatticeLaws] {F : Product W R}
  {T T' Q : Gate W R} {x y : ValuedOriginComponent W R}

/-- Use the same cutoff law in both directions. Neither the signal
size nor the dimension of the registers appears in the law. -/
theorem both (hL : 0 < L) (hC : 0 < C) (h : Rate F (L * C))
    (hx : Strip x (T.act (F.point h.plays)) (L * H))
    (hy : Strip y (Q.act (T'.act (F.point h.plays))) (L * H))
    (hk : Strip (T.act (valuedComponentOrigin W R))
      (Q.act (T'.act (valuedComponentOrigin W R))) (L * K)) :
    (decay hC H K).Controls L x y ∧ (decay hC H K).Controls L y x :=
  ⟨chain hL hC hx hy (h.inward.act T) ((h.outward.act T').act Q) hk,
    chain hL hC hy hx ((h.inward.act T').act Q) (h.outward.act T) hk.symm⟩

end
end SectionConjecture.LogBound.WireDecay
