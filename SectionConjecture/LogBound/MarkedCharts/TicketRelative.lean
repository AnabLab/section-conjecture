import SectionConjecture.LogBound.MarkedCharts.EdgeDiscrepancy
import SectionConjecture.LogBound.MarkedCharts.Transported

/-!
# Transport from two independently marked frames

Trmark 189–211 and 372–379. Two points of the full frame torsor, each
given by its change from the reference frame at its mark, determine the
integral transport along the arithmetic route at every level `l ≤ b`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open EtalePathAction (Line)

/-- Restore the reference transport from two independently marked points
of the full frame torsor. The chart at the second point is arbitrary. -/
theorem IsFrameTorsor.ticket_relative
    {I : Type} [Fintype I] [DecidableEq I] {b l : ℕ}
    {H : Hall} {X : ArithmeticSystem 2 H I} {h : X.Integral}
    {F : Torsor H.A (GL I (ZMod (2 ^ b)))}
    (hF : IsFrameTorsor h.onAnchorZ b F)
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    (p : Line (H.loc H.zero).toRingHom (H.loc t).toRingHom)
    (hl : l ≤ b) (x : H.Fiber s F) (y : H.Fiber t F)
    (u v : GL I (ZMod (2 ^ b)))
    (hx : F.pushSol u (hF.tag.frame s) = x)
    (hy : F.pushSol v (hF.tag.frame t) = y) :
    (reduce hl v)⁻¹ *
        ((reduce hl (hF.matrix p y))⁻¹ * reduce hl (hF.matrix p (r.sol x))) *
          reduce hl u =
      GeneralLinearGroup.map (PadicInt.toZModPow l) (h.trZ s t r) := by
  have hg : F.pushSol (v * level h.onAnchorZ b (H.moor s t r) * u⁻¹) (r.sol x) = y := by
    rw [← hx, ← hy]
    exact (edge_discrepancy F r _ _ _ u v _ (hF.tag.frame_transport s t r)).2 rfl
  rw [hF.relative p hl hg, map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_right,
    inv_mul_cancel_left]
  refine (reduce_level h.onAnchorZ hl (H.moor s t r)).trans ?_
  rw [← h.onAnchorZ_moor]
  rfl

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
