import SectionConjecture.LogBound.SeedEstimates.ScalarBills
import SectionConjecture.LogBound.PriceChange.InvoiceJobs
import SectionConjecture.LogBound.PriceChange.BookedMenus

/-!
# Read both menus directly from the reservation

Trcal 153–189 and trchoice 371–425. The two issued bills already
determine the menus and ancillary forms, before the number of marks,
the choice of plan, or the selected thermal layer. Both auxiliary
probes may be given height zero. The actual joint reference still
uses the prescribed ray.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills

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

local instance billedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance billedRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

open Plant.Readings (count)

open ArchSlice MarkedArray

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)

/-- Both recipes, read at the original labels. -/
def recipes : v.Z ⊕ s.Z → Recipe :=
  Sum.elim (fun x => (R.bill x).invoice.recipe) (fun y => (p.bill y).invoice.recipe)

/-- The two allowances for the ancillary registers. -/
def fees : v.Z ⊕ s.Z → ℝ :=
  Sum.elim (fun x => (R.bill x).invoice.budget) (fun y => (p.bill y).invoice.budget)

/-- One address in the finite menu. -/
def input (l : v.Z × s.Z) : PairPlan.Input :=
  recipeInput p.recipes (.inl l.1) (.inr l.2)

local notation "accuracy" => Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
  (5 * Request.count h d)

/-- The five inputs of `preparedPanel` on every array whose slots
use the two original invoices and the auxiliary probes. -/
def Pays (E : ℕ) : Prop :=
  ∀ {k η G : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {e : Request h d → Test → ℝ} {M : v.Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → v.Z}
    (V : MarkedArray a v.ι R.regime η R.J accuracy e G M entry)
    (_inner : ∀ β ≤ R.regime.βmax, ∀ z : ℂ,
      ‖z‖ ≤ Real.exp (-R.regime.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test) (l : v.Z × s.Z),
    (∀ j, let q := V.pairAt i j
      q.moving.budget.invoice.recipe = (R.bill l.1).invoice.recipe ∧
      q.moving.budget.invoice.budget ≤ (R.bill l.1).invoice.budget ∧
      q.scalar.budget.invoice.recipe = (p.bill l.2).invoice.recipe ∧
      q.scalar.budget.invoice.budget ≤ (p.bill l.2).invoice.budget) →
    (∀ j, (V.pairAt i j).moving.t ≤ 0 ∧ (V.pairAt i j).scalar.t ≤ 0) →
    V.JobsWithin i E ∧
    (∀ j, (V.pairAt i j).moving.prep.meal.menu = (p.input l).moving) ∧
    (∀ j, (V.pairAt i j).scalar.prep.meal.menu = (p.input l).scalar) ∧
    (∀ j, (V.pairAt i j).moving.prep.anc.form = (p.input l).left) ∧
    ∀ j, (V.pairAt i j).scalar.prep.anc.form = (p.input l).right

theorem eventually_pays (S : MarkedWires.Shape) (band ε : ℝ) (time : ℕ) :
    ∀ᶠ E in atTop, p.Pays E := by
  have pos : 0 < accuracy := Book.accuracy_pos
    (div_pos (div_pos (allowance_pos (div_pos hδ (by norm_num)) hB)
      (by norm_num)) (by norm_num)) (Book.groups_pos h d)
  filter_upwards [invoice_jobs p.recipes p.fees S band ε time R.J 0] with E paid
  intro k η G U τ T Γ fin m a pol law e M entry V inner i l
  exact paid V pos inner i (.inl l.1) (.inr l.2)

end
end SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills
