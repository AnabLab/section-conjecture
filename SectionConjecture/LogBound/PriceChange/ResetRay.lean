import SectionConjecture.LogBound.PriceChange.RayLayout
import SectionConjecture.LogBound.PassiveWindows.WarmPost

/-!
# Reading a nominated ray in the output coordinates

Trmark 306–319 and trmean 23–35. A single prescribed identification
of the mixed ray is used for all of the arithmetic digits. Compare
the installed reference with this one after changing the moving
coordinates on every replica of the active page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open LeafTemplates LeafPlacement
open scoped Alphabet Grid

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks PassiveWindows
open SurfaceEnergy.JetCost

local instance resetRaySky : InterpolationSystem := recovery.sky
local instance resetRayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {R : Type} {m m' : Menu}
    {k α ε : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x : c.fuel.A Z} (l : Link s x ε) {t : ℕ}
    (q : FlagMetric.RayCharts Z)
    (n : ℕ) (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')

local notation "K₀" => RecoveryOrders.K (fest I M) n
local notation "K₁" => RecoveryOrders.K (fest I s.M') n
local notation "X₀" => ArithmeticPlans.table (K₀) (s.Y × s.d.W) s.d.pile
local notation "Y₀" => ArithmeticPlans.table (K₁) (s.Y' × s.d'.W) s.d'.pile

set_option maxHeartbeats 400000 in
/-- Apply the same digit layout at an internal link. The axis equation
refers to the finite alphabets only. No symmetry of the reference point
or the expression on it is required. -/
theorem DigitLayout.Represents.resetAt {T : Reg ℕ} {u : R → List ℝ} {pick : R}
    {a : DigitLayout (X₀) T (Y₀) (pairSites k m m') u} {E : Z ≃ s.Y × s.Y'}
    (h : a.Represents (menuPair (K₀) (K₁) s.d.meal s.d'.meal hm hm') pick
      (rayReference k (pageLen c.fuel.B n) (M n) (s.M' n) s.d s.d' E q s.J t))
    (ρ : Equiv.Perm s.Y)
    (hE : l.e.toEquiv.trans (ρ.prodCongr (Equiv.refl s.Y')) = E)
    {ref : Hall c.fuel.C (((X₀).prod (Y₀)).safe c.fuel.C.mood)}
    (href : ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' n
      (.perm l.e.toEquiv (q.expr s.J (t * ScaleCap.width)))) :
    a.Matches
      (fun i => before (K₀) c.fuel.C (atSlot s.d.meal (same s.d.meal hm) i))
      (fun j => before (K₁) c.fuel.C (atSlot s.d'.meal (same s.d'.meal hm') j)) pick
      (run (AdmissibleGate.perm (X := (X₀).safe c.fuel.C.mood)
        (Y := (X₀).safe c.fuel.C.mood)
        ((K₀).send s.d.pile (ρ.prodCongr (Equiv.refl s.d.W))) ⨷
        (idG : (Y₀).safe c.fuel.C.mood ⇝ (Y₀).safe c.fuel.C.mood)) ref) := by
  subst E
  refine h.matchesAt (inferInstance : Fact (FlagTests.FlagTemplateLaws c.fuel.C)).out
    (fun _ _ => rfl) ?_
  rw [href]
  exact (jointReference_warm (fest I M) (fest I s.M') s.d s.d' n
    (.perm (l.e.toEquiv.trans (ρ.prodCongr (Equiv.refl s.Y')))
      (q.expr s.J (t * ScaleCap.width)))).trans
    (JointCast.warm_post_left (fest I M) (fest I s.M') s.d s.d' n
      (q.expr s.J (t * ScaleCap.width)) l.e.toEquiv ρ)

end
end SectionConjecture.LogBound.PriceChange
