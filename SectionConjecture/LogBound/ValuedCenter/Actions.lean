import SectionConjecture.LogBound.ValuedCenter.Natural
import SectionConjecture.LogBound.Taps.Family

/-!
# Actions on the centered component

Lemmas 21.4–21.5. The finite volume correction comes first.
The optional further real translate is the same on both sides.
No membership in the component of the origin is required of
the uncorrected lattice.
-/

namespace SectionConjecture.LogBound.ValuedCenter

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {d : Bulk ι} {X Y : Frame ι} {R : Reg ι}
    [ValuedLatticeLaws]


variable {r : ValuedOriginComponent W R} {s : ℝ}

/-- A change of marking at a centered point. -/
theorem change (g : ∀ i, Equiv.Perm (R i)) {x y : ValuedRegisterLattice W R}
    (h : x.push R.toFrame (ValuedAction.Gate.perm W R g).mat
      (ValuedAction.Gate.perm W R g).onto = y)
    (hr : r.val = shift (center x) s) :
    ((ValuedAction.Gate.perm W R g).act r).val = shift (center y) s := by
  rw [ValuedAction.Gate.value, hr, ValuedLattice.push_shift, rename x g, h]

variable {p : ValuedPresentation W R.bulk R}
    {D : ValuedAction.Gate W R} {Γ Δ : Reg ι}

/-- Two literal inverse expansions on the raw presentation
fix the actual normalized reference. -/
theorem stabilize (hf : Taps.Admits p D.mat Γ) (hb : Taps.Admits p D.inverse.mat Δ)
    (hr : r.val = shift (center p.lat) s) : D.act r = r := by
  apply Component.ext
  have e := ValuedLattice.push_eq_of_inverse (hm := D.onto) D.right
    hf.literal.lat_arrow hb.literal.lat_arrow
  rw [D.value, hr, ValuedLattice.push_shift]
  exact congrArg (fun a => shift a s) (fixed _ (h := D.onto) e)

end
end SectionConjecture.LogBound.ValuedCenter
