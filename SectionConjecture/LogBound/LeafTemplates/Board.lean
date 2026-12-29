import SectionConjecture.LogBound.LeafTemplates.Expression
import SectionConjecture.LogBound.LeafTemplates.Menu

/-!
# The actual moving digit data on the selected board

Proof-TemplateProducts §§3–4. Every physical leaf is a product of
templates of the temperatures specified by the common menu with the
remaining slots at the origin. Include the tray used for sampling.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open VolumeComparison LeafPlacement

open BoundaryCosts.Physical PriceBounds Schanuel.ThermalPrice FinitePanels

variable [Digit] [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε} {n r : ℕ} (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {m : Menu} (h : s.d.meal.menu = m)

local notation "mark" => SamplingData.sample p v r b hb φ

/-- The positions and widths depend only on the thermal scale and menu. -/
def sites (k : ℝ) (m : Menu) (l : Slot (layout m)) : List ℝ :=
  widths k (entry m l)

/-- Exact decomposition of the pre-gate representative used by the
column estimate. The width list is independent of the cast and marking. -/
theorem on_board (t : (mark).v.s.Tray) (l : Slot (layout m)) :
    Displays (LeafGates.input p v hb φ (same s.d.meal h) t l) (sites k m l) := by
  have hw (Y : Type) [PeriodBounds.Alphabet Y] :
      ((((fest I M).K b.n).row Y).safe a.c.fuel.C.mood).Warm :=
    a.c.fuel.warm_page b.n Y
  have hx := (seed ((fest I M).K b.n) a.c.fuel.C hw
    (atSlot s.d.meal (same s.d.meal h) l)).finish
  rw [form s.d.meal h l] at hx
  exact hx.extra t.reg

end
end SectionConjecture.LogBound.LeafTemplates
