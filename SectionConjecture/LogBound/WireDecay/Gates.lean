import SectionConjecture.LogBound.WireDecay.Bound

/-!
# A bounded link between the gated origins

Lemma 22.1 (`lem:compile5`), the comparison through the two
images of the origin. The scaled matrix bounds can be chosen
uniformly over receiver labels. A permutation on the present
costs zero.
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

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι} [ValuedLatticeLaws]
  {a b d : ℝ}

open PadicSchanuel.LatticeGeometry

/-- Explicit common bound for a gate and its inverse, in raw units. -/
def Within (T : Gate W R) (d : ℝ) : Prop :=
  (∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin valuationPlace) (d / W.t i) (T.mat i)) ∧
    ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin valuationPlace) (d / W.t i) (T.inverse.mat i)

variable {T T' Q : Gate W R}

omit [ValuedLatticeLaws] in
/-- A relabeling does not use any of the height allowance. -/
theorem perm (W : ValuedEnvironment ι) (R : Reg ι) (f : ∀ i, Equiv.Perm (R i)) :
    Within (Gate.perm W R f) 0 := by
  refine ⟨.of_forall fun i => ?_, .of_forall fun i => ?_⟩
  · rw [zero_div]
    exact Gate.perm_bound (f i)
  · rw [zero_div]
    exact Gate.perm_bound (f i).symm

omit [ValuedLatticeLaws] in
/-- A common bound on the last gate suffices on every present. -/
theorem Within.passive (h : Within T d) (S : Reg ι) : Within (T.passive S) d := by
  refine ⟨h.1.mono fun i hi => ?_, h.2.mono fun i hi => ?_⟩ <;>
    simpa only [zero_add] using! (MatrixHeight.LocalBound.one (κ := S i)).kronecker hi

/-- Apply the scaled bound from [S] to the actual point at the origin. -/
theorem Within.strip (h : Within T d) :
    Strip (T.act (valuedComponentOrigin W R)) (valuedComponentOrigin W R) d := by
  have k := PhP.strip T.onto T.right h.1 h.2 (Strip.refl (originₚ W R) le_rfl)
  rw [zero_add] at k
  exact ⟨Component.val_le.mp k.1, Component.val_le.mp k.2⟩

/-- The first and second last gates and the transfer can have
different bounds. The transfer acts only on the second point. -/
theorem link (h : Within T a) (k : Within T' b) (l : Within Q d) :
    Strip (T.act (valuedComponentOrigin W R))
      (Q.act (T'.act (valuedComponentOrigin W R))) (a + (d + b)) := by
  have hq : Strip (Q.act (valuedComponentOrigin W R))
      (Q.act (T'.act (valuedComponentOrigin W R))) b := by
    rw [strip_iff, Gate.calls, Gate.calls, ← strip_iff]
    exact k.strip.symm
  exact h.strip.trans (l.strip.symm.trans hq)

/-- The wire bounds are unchanged between the corresponding images. -/
theorem Bound.act {x y : ValuedOriginComponent W R}
    (h : Bound d x y) (T : Gate W R) : Bound d (T.act x) (T.act y) := by
  intro q hq
  rw [Gate.calls]
  exact h q hq

end
end SectionConjecture.LogBound.WireDecay
