import SectionConjecture.LogBound.PriceChange.DigitRead
import SectionConjecture.LogBound.PriceChange.UniformJoint

/-!
# Fixed digit coordinates for a prescribed ray test

Trcal 153–189 and Proof-PrescribedRows §§1–2. Select the pair
of menus and the reference chart in arithmetic coordinates.
At the cast the paid reference identity identifies the one
selected leaf. This leaves all digit permutations unchanged.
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

variable {R : Type} {m m' : Menu}

section Arithmetic

variable [OperatorBounds] {ι : Type} {k : ℝ} (hk : 0 < k)
    (l : ι → ℕ) (M M' T : Reg ι) {P Q : SeedTable}
    {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y]
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)
    (hm : d.meal.menu = m) (hm' : e.meal.menu = m')
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (E : Z ≃ X × Y)
    (q : FlagMetric.RayCharts Z) (J : ℝ) (time : ℕ)
    {n : ℕ} {left right : ResidueForm}
    (hd : q.depth = n) (hl : d.anc.form = left) (hr : e.anc.form = right)

local notation "K₀" => ArithmeticPlans.mk k l M
local notation "K₁" => ArithmeticPlans.mk k l M'

include hk hd hl hr in
/-- All finite coordinates are available before the price
system is chosen. The chosen list is given at scale one as in a
pair plan, and the resulting layout has the actual widths. -/
theorem ray_layout {u : R → List ℝ} {t : ℝ}
    (fit : Fits (Sum.elim (pairSites 1 m m') u) t) (pick : R)
    (hp : u pick = jointWidths (FlagMetric.RayCharts.form J (time * ScaleCap.width) n)
      left right ()) :
    ∃ a : DigitLayout ((K₀).table (X × d.W) d.pile) T ((K₁).table (Y × e.W) e.pile)
        (pairSites k m m') (fun i => (u i).map (k * ·)),
      a.Represents (menuPair (K₀) (K₁) d.meal e.meal hm hm') pick
        (rayReference k l M M' d e E q J time) := by
  apply menu_layout (K₀) (K₁) d.meal e.meal hm hm' rfl rfl T (scaled_pair_fits fit hk) pick
  rw [hp]
  exact uniform_ray_display k l M M' d e E q J time hd hl hr ()

end Arithmetic

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks PassiveWindows
open SurfaceEnergy.JetCost

local instance rayLayoutSky : InterpolationSystem := recovery.sky
local instance rayLayoutLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {k α ε : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : c.fuel.A Z} (l : Link s x ε) {t : ℕ}
    (q : FlagMetric.RayCharts Z) (hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = z)
    (n : ℕ) (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')

local notation "K₀" => RecoveryOrders.K (fest I M) n
local notation "K₁" => RecoveryOrders.K (fest I s.M') n
local notation "X₀" => ArithmeticPlans.table (K₀) (s.Y × s.d.W) s.d.pile
local notation "Y₀" => ArithmeticPlans.table (K₁) (s.Y' × s.d'.W) s.d'.pile

/-- Read the fixed reference and every pair of pre-gate inputs.
The point equation is exactly the one returned by
`Physical.CentreTest.paid` at the chosen cast. -/
theorem DigitLayout.Represents.testAt {T : Reg ℕ} {u : R → List ℝ} {pick : R}
    {a : DigitLayout (X₀) T (Y₀) (pairSites k m m') u}
    (h : a.Represents (menuPair (K₀) (K₁) s.d.meal s.d'.meal hm hm') pick
      (rayReference k (pageLen c.fuel.B n) (M n) (s.M' n) s.d s.d' l.e.toEquiv q s.J t))
    {ref : Hall c.fuel.C (((X₀).prod (Y₀)).safe c.fuel.C.mood)}
    (href : ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' n (l.testAt q hq).expr) :
    a.Matches
      (fun i => before (K₀) c.fuel.C (atSlot s.d.meal (same s.d.meal hm) i))
      (fun j => before (K₁) c.fuel.C (atSlot s.d'.meal (same s.d'.meal hm') j)) pick ref :=
  h.matchesAt (inferInstance : Fact (FlagTests.FlagTemplateLaws c.fuel.C)).out
    (fun _ _ => rfl) ((rayReference_testAt l q hq n).trans href.symm)

end
end SectionConjecture.LogBound.PriceChange
