import SectionConjecture.LogBound.PriceChange.SlicePanel
import SectionConjecture.LogBound.PriceChange.SeedReference

/-!
# Compiling a panel from one paid joint reference

Trcal 153–189, trwindow 209–221. The initial trays can be empty.
The finite approximation and all extra slots are chosen here.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance compileSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice SeedEstimates PriceBounds PeriodBounds.ExactCosts Arith
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n)) (D : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    {u : Unit → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)
    (hs : 0 < signal k r)

local notation "p₀" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (p₀) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "movingJob" => job v.moving.ℓ v.move.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

set_option maxHeartbeats 400000 in
/-- Choose both trays from the physical comparison, with one reference
leaf for the joint ray. The original factor arrays and last gates are
kept definitionally for the window comparison. -/
def compilePanel {ξ V : ℝ} (hξ : 0 < ξ) (a₀ : Installed (chart₀) r ξ V)
    (href : ∀ i, Displays a₀.ref (u i))
    (M : Safe a.c.pod.C.mood)
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    (g : M.post ◇ (chart₀).Y.post ⇝ M.post ◇ (chart₀).Y.post)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C) (hK : gateAllowance m + gateAllowance m' ≤ K) :
    Panel (chart₀) z fit (.leaf ()) q hc K hz r hs ξ V (displacement a₀ M g) := by
  let ref := a₀.reference default default hξ hs
  let W := ref.choose
  have hw₀ := ref.choose_spec
  have hδ : 0 < ξ / 32 * signal k r := by positivity
  let trays := exists_transport_trays v he inner cal hb φ D W hδ M ho q
  exact slicePanel v he inner cal hb φ z D hm hm' fit (.leaf ()) q hc K hz d hs a₀ W
    hw₀.1.2.2.choose_spec hw₀.2.1 hw₀.2.2.1 hw₀.2.2.2 (fun _ => a₀.ref) href rfl
    M ho hw hm₀ g trays.choose trays.choose_spec hD hE hC hK



end
end SectionConjecture.LogBound.PriceChange
