import SectionConjecture.LogBound.PriceChange.SeedColumns
import SectionConjecture.LogBound.PassiveWindows.SourceTrays
import SectionConjecture.LogBound.PassiveWindows.SourceReferences

/-!
# Two fixed trays for all phases of the sample

Trcal 153–189 and trwindow 209–221. Keep the moving and scalar
slots and the two central representatives fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open Pitch.Stock PassiveWindows
open scoped Alphabet

local instance sampledTraysSky : InterpolationSystem := recovery.sky

open scoped Grid
attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

variable {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)

local notation "mark" => SamplingData.sample p v r b hb φ

variable {m : Menu} (hm : s.d.meal.menu = m)
    (hr : LeafGates.Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (hv : GateModulus a.c s.ℓ s.σ s.g)
    (D : s.Disk b)

local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "src₀" => seedSource (a := a) (s := s) (b := b) hm hr hv

/-- The two central points are fixed before rotating the inputs. -/
structure Centres {k : ℝ} {w : Regime} {P d : ℕ} (c : ProductDisks.Chart w k P d) where
  t : c.s.Tray
  q : c.v.Tray
  y : Hall c.F.C (c.X ◇ t.reg)
  b : Hall c.F.C (c.Y ◇ q.reg)

/-- Use the moving centre of the reference on the enlarged tray
and the separately chosen split point on the scalar side. -/
def centres {k : ℝ} {w : Regime} {P d : ℕ} {c : ProductDisks.Chart w k P d}
    (W : SourceReference c) {t : c.s.Tray} (ht : W.t ≤ t)
    {q : c.v.Tray} (B : Hall c.F.C (c.Y ◇ q.reg)) : Centres c :=
  ⟨t, q, thru ht W.y, B⟩

variable (c₀ : Centres ((p.sample v r b hb φ).chart D))

/-- These are the actual arrays of the two preparations. -/
def seedTrays : SourceTrays (chart₀) where
  t := c₀.t
  q := c₀.q
  x z := LeafColumns.array (c := chart₀) (src₀) (fun u => angles φ.u φ.j (z, u))
    z (tree (layout m)) c₀.t
  y := c₀.y
  a z := scalarPoint p v hb φ z c₀.q
  b := c₀.b

local notation "rows₀" => seedTrays p v hb φ hm hr hv D c₀

/-- The paid preparations are exact simultaneously at every phase. -/
theorem seed_exact (z : UnitAddTorus (Fin n)) :
    (chart₀).s.bends c₀.t ((rows₀).x z) = (chart₀).A z ∧
      dist ((chart₀).v.place c₀.q ((rows₀).a z)) ((chart₀).scalar z) = 0 :=
  ⟨seed_bends p v hb φ z hm hr hv D ((rows₀).factors z) rfl,
    scalar_cost p v hb φ z D ((rows₀).factors z) rfl⟩


end
end SectionConjecture.LogBound.PriceChange
