import SectionConjecture.LogBound.BoundaryCosts.Link

/-!
# Scalar discrepancies from the full product at a lift

Trchoice 425–438 and trcal 449–495. Compare any proposed product on
the original band with the marked state. The scalar discrepancy is
bounded by the full discrepancy plus the existing link allowance, even
if the proposed moving part is different.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT Filter
open HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Construction BoundaryCosts JointPlan Realization PassiveWindows
open ProductDisks SurfaceEnergy.JetCost
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet

private theorem right_le_full {A : Arena} {D E : Type} (x y : A D) (v w : A E) :
    dist v w ≤ dist (x ⊠ v) (y ⊠ w) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k α ε δ : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [AddCommGroup Z]
    {z : c.fuel.A Z} (l : Link s z ε)

local notation "unit₀" => (ScaleCap.width * √(Real.log k))

/-- The scalar error of an arbitrary proposed product is at most
its restored error plus the comparison already paid at the lift. -/
theorem Link.scalar_le_restored (u : c.fuel.A s.Y) (v : c.fuel.A s.Y') :
    dist v l.v / unit₀ ≤ dist (Link.restore l.e u v) z / unit₀ + ε / 128 := by
  have hn : 0 ≤ unit₀ := by rw [rig_width]; positivity
  rw [Link.dist_restore]
  let full := run l.e.toEquiv (c.fuel.A.shift z (-ScaleCap.l))
  have h := (right_le_full u (s.y 0) v l.v).trans (dist_triangle _ full _)
  rw [dist_comm full] at h
  exact (div_le_div_of_nonneg_right h hn).trans
    (by rw [add_div]; exact add_le_add le_rfl l.pair)

/-- It suffices to approximate the split start and the restored
product. Reserve exactly one link allowance before applying the gate. -/
theorem Link.room_of_restored (u : c.fuel.A s.Y) (x v : c.fuel.A s.Y')
    (room : (dist s.y' x + dist (Link.restore l.e u v) z) / unit₀ <
      6 * ε / 128 - δ) :
    (dist s.y' x + dist v l.v) / unit₀ < 7 * ε / 128 - δ := by
  rw [add_div] at room ⊢
  linarith only [room, l.scalar_le_restored u v]

end
end SectionConjecture.LogBound
