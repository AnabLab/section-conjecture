import SectionConjecture.LogBound.PlaneAnchor.StripRay
import SectionConjecture.LogBound.PlaneAnchor.StripCorrection

/-!
# Comparing a plane chart with the marking of a joining strip

The first two parameters describe the base path and the distance to the
face. The last one is the angle of a full positive turn. Comparing over
the entire connected product keeps the same correction on both sheets.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Matrix Filter Set
open scoped Topology unitInterval Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X] {V : Panel 2 H n} {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w)

local notation "R" => (I × I) × I

/-- Coordinates of a chart on a whole turn over the punctured window.
The last two conditions refer to the actual plane points. -/
structure Patch (m : R → H.Mark) (W : Set (I × I)) where
  y : R → X
  z : R → ℂ
  point : ContinuousOn y (W ×ˢ univ)
  log : ContinuousOn z (W ×ˢ univ)
  at_end : ∀ v ∈ W, y (v, 1) = y (v, 0)
  turn : ∀ v ∈ W, z (v, 1) = z (v, 0) + 1
  mem : ∀ v ∈ W ×ˢ univ, y v ∈ S.domain
  time : ∀ v ∈ W ×ˢ univ, Puiseux.q (z v) = w (y v)
  loc : ∀ v ∈ W ×ˢ univ, H.loc (m v) = H.loc (S.mark (y v) (z v))

variable {S} {m : R → H.Mark} {W : Set (I × I)}

/-- A single rational correction for the original and turned lifts.
The overlap input compares pointwise choices with continuous periods. -/
theorem Patch.change (P : S.Patch m W) (hw : IsConnected W)
    (hm : ContinuousOn (fun v => (V.P (m v)).val) (W ×ˢ univ))
    (overlap : ConstantChanges V) :
    ∃ B : GL n ℚ, ∀ v ∈ W,
      (∃ e, V.shift (m (v, 0)) (S.mark (P.y (v, 0)) (P.z (v, 0))) e = B) ∧
      (∃ e, V.shift (m (v, 1)) (S.mark (P.y (v, 0)) (P.z (v, 0) + 1)) e = B) := by
  let T := ↥(W ×ˢ (univ : Set I))
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp (hw.prod isConnected_univ)
  have hc := S.continuous_period P.point.domRestrict P.log.domRestrict
    (fun i => P.mem _ i.property) (fun i => P.time _ i.property)
  obtain ⟨B, hb⟩ := overlap (fun i : T => m i.val)
    (fun i => S.mark (P.y i.val) (P.z i.val)) (fun i => P.loc _ i.property) hm.domRestrict hc
  refine ⟨B, fun v hv => ⟨⟨_, hb ⟨(v, 0), hv, mem_univ _⟩⟩, ?_⟩⟩
  rw [← P.at_end v hv, ← P.turn v hv]
  exact ⟨_, hb ⟨(v, 1), hv, mem_univ _⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
