import SectionConjecture.LogBound.AbelianPanel.DivisionRows
import SectionConjecture.LogBound.PathLifts.Cut

/-!
# The carried copy of a fixed long root

Apply the band comparison at its top level to the actual solution
defined by the root. The integral label is read in the transported
marking, even if the route acts on the constants of the cover.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Geo

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h l : ℕ}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}

set_option maxHeartbeats 400000 in
/-- Supply the action premise by `move l le_rfl` from `on_tilt_route`.
The point premise can use the projected common root from `panelMark_fixed`. -/
theorem DivisionCover.carried_fixed_root (C : DivisionCover Y (2 ^ l))
    (x y : H.Mark) (q : H.Route (H.loc x) (H.loc y))
    (p : PathCoordinates.Mark h (2 ^ l) (atMark G Y x))
    (k : PathCoordinates.Mark h (2 ^ l) (atMark G Y y))
    (move :
      let e : 2 ^ l = 2 ^ (l - l) * 2 ^ l := by rw [Nat.sub_self, pow_zero, one_mul]
      ∀ (a : Sol (H.eval x) C.B) z, p.point z = C.specialize (map_eval x) a →
        (PathLifts.cut k e (by positivity) (by positivity)).point z =
          C.specialize (map_eval y)
            (EtalePathAction.sol (x := H.eval x) (y := H.eval y) q a))
    (z : Fin h → ℤ) (X : G.pt (base H)) (root : p.point (Marking.reduce (2 ^ l) z) = X) :
    ∃! a : Sol (H.eval x) C.B,
      C.specialize (map_eval x) a = X ∧
        k.point (Marking.reduce (2 ^ l) z) = C.specialize (map_eval y)
          (EtalePathAction.sol (x := H.eval x) (y := H.eval y) q a) := by
  obtain ⟨a, ha, unique⟩ := C.lift (map_eval x) X (root ▸ p.over_point (Marking.reduce (2 ^ l) z))
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => unique b hb.1⟩
  have eq := move a _ (root.trans ha.symm)
  rw [PathLifts.point, Nat.sub_self, pow_zero, one_smul] at eq
  exact eq

end SectionConjecture.LogBound.AbelianPanel
