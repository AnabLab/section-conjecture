import SectionConjecture.LogBound.PriceChange.MenuEntry

/-!
# The format pair used by a selected thermal plan

Trchoice 371–425. Select a pair of format indices for all four common
tests and a pair for H before reading the marked array. The selected
entry of the book fixes both ancillary forms as well as the menus.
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

local instance selectedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance selectedRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

open Plant.Readings (count)

open ArchSlice MarkedArray

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} {p : ScalarBills R s}

namespace Menus

variable {depth time : ℕ} {T₀ : ℝ} (m : p.Menus depth time T₀)

/-- Read the selected formats in table order. -/
def choice (l : Choices v s) (j : Test) := if j = .H then l.2 else l.1

theorem entry_index (ν : Request h d) (l : Choices v s) (j : Test) :
    (m.entry ν l j).index = choice l j := by
  rcases eq_or_ne j Test.H with rfl | h
  · simp [entry, choice]
  · simp [entry, choice, h]

/-- Supply the jobs and the four menu equalities at the actual entry
from invoices on every slot, allowing different slots to use the same
recipe and a smaller ancillary budget. -/
theorem selected_jobs (l : Choices v s)
    {k η G : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {Γ : Type} [Fintype Γ] {copies : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {e : Request h d → Test → ℝ} {M : v.Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (copies ν j) → v.Z}
    (V : MarkedArray a v.ι R.regime η R.J
      (Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2) (5 * Request.count h d)) e G M entry)
    (inner : ∀ β ≤ R.regime.βmax, ∀ z : ℂ,
      ‖z‖ ≤ Real.exp (-R.regime.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)
    (invoice : ∀ j, let q := V.pairAt i j
      q.moving.budget.invoice.recipe = (R.bill (choice l i.2).1).invoice.recipe ∧
      q.moving.budget.invoice.budget ≤ (R.bill (choice l i.2).1).invoice.budget ∧
      q.scalar.budget.invoice.recipe = (p.bill (choice l i.2).2).invoice.recipe ∧
      q.scalar.budget.invoice.budget ≤ (p.bill (choice l i.2).2).invoice.budget)
    (sign : ∀ j, (V.pairAt i j).moving.t ≤ 0 ∧ (V.pairAt i j).scalar.t ≤ 0) :
    V.JobsWithin i m.E ∧
    (∀ j, (V.pairAt i j).moving.prep.meal.menu = (p.input (m.entry i.1 l i.2).index).moving) ∧
    (∀ j, (V.pairAt i j).scalar.prep.meal.menu = (p.input (m.entry i.1 l i.2).index).scalar) ∧
    (∀ j, (V.pairAt i j).moving.prep.anc.form = (p.input (m.entry i.1 l i.2).index).left) ∧
    ∀ j, (V.pairAt i j).scalar.prep.anc.form = (p.input (m.entry i.1 l i.2).index).right := by
  rw [entry_index]
  exact m.paid V inner i (choice l i.2) invoice sign

end Menus
end
end SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills
