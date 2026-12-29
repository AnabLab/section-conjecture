import SectionConjecture.LogBound.JointPlan.Centres.SplitTargets
import SectionConjecture.LogBound.BoundaryCosts.Link

/-!
# Comparing the actual split targets with one pair of seeds

In trcal 114–189 the Taylor endpoint is compared with the final scalar
target. The initial scalar remains the constant part of the issued disk.
Use the other two comparisons at the moving centre and on the full measured
product of this same lift. The chart changes cost zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.Link

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
  {s : Seeds I M w α} {η : ℝ} {x : c.fuel.A Z}
  {S C ε T T' : ℝ} {a : ℂ → ℝ → c.fuel.A s.Y} {sector : Set ℝ}
  (z : ProbeProducts.Targets c.fuel.A Z s.Y s.Y')

/-- A separately constructed Taylor endpoint can pay for its distance
from the nominated scalar target. Both targets use the original marking. -/
def of_endpoint (v : c.fuel.A s.Y') (pos : 0 ≤ s.J)
    (disk : SpecAt T k S C ε a s.y sector) (hT : T ≤ ScaleCap.width)
    (split : Arena.Caps 0 T' s.y') (hT' : T' ≤ ScaleCap.width)
    (final : Arena.Caps 0 ScaleCap.width v)
    (move : dist (s.y 0) z.moving ≤ η / 512 * (ScaleCap.width * √(Real.log k)))
    (endpoint : dist v z.scalar ≤ η / 512 * (ScaleCap.width * √(Real.log k)))
    (product : dist z.product x ≤ η / 512 * (ScaleCap.width * √(Real.log k))) : Link s x η := by
  refine of_blocks z.e v pos disk hT split hT' final z.moving z.scalar z.product
    move endpoint ?_ product
  rw [z.placed, dist_self]
  exact dist_nonneg.trans product

/-- When Taylor targets the nominated scalar itself, the cap follows from
the two restrictions of the probes. Only the moving and product estimates remain. -/
def of_targets (pos : 0 ≤ s.J)
    (disk : SpecAt T k S C ε a s.y sector) (hT : T ≤ ScaleCap.width)
    (split : Arena.Caps 0 T' s.y') (hT' : T' ≤ ScaleCap.width)
    (move : dist (s.y 0) z.moving ≤ η / 512 * (ScaleCap.width * √(Real.log k)))
    (product : dist z.product x ≤ η / 512 * (ScaleCap.width * √(Real.log k))) : Link s x η :=
  of_endpoint z z.scalar pos disk hT split hT' z.scalarCap move
    (by rw [dist_self]; exact dist_nonneg.trans product) product

end SectionConjecture.LogBound.Link
