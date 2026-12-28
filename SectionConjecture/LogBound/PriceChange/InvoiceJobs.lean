import SectionConjecture.LogBound.PriceChange.ArrayDesign
import SectionConjecture.LogBound.PriceChange.FinitePairs
import SectionConjecture.LogBound.SeedEstimates.IssuedPair

/-!
# Both issued jobs from the original recipes

Trcal 153–189. Take the common job bound before the sample and the
alternative. At each request identify the two invoice signatures and
use the same bound even when the fields and seating plans vary.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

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

variable {I : Type} [Finite I] (r : I → Recipe) (cost : I → ℝ)

/-- Assemble the two menus and both ancillary forms at the original labels. -/
def recipeInput (x y : I) : PairPlan.Input :=
  ⟨(r x).menu, (r y).menu, (r x).side, (r y).side⟩

/-- This eventual condition can be used directly in `PairPlan.booked_menus`.
Only the two full jobs require a cap on the probes. -/
theorem invoice_jobs (S : MarkedWires.Shape) (band ε : ℝ) (t : ℕ) (J cap : ℝ) :
    ∀ᶠ E : ℕ in atTop, ∀ {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry)
    (_ha : 0 < α)
    (_inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

    (x y : I),
    (∀ j, let p := v.pairAt i j
      p.moving.budget.invoice.recipe = r x ∧ p.moving.budget.invoice.budget ≤ cost x ∧
      p.scalar.budget.invoice.recipe = r y ∧ p.scalar.budget.invoice.budget ≤ cost y) →
    (∀ j, (v.pairAt i j).moving.t ≤ cap ∧ (v.pairAt i j).scalar.t ≤ cap) →
    v.JobsWithin i E ∧
    (∀ j, (v.pairAt i j).moving.prep.meal.menu = (recipeInput r x y).moving) ∧
    (∀ j, (v.pairAt i j).scalar.prep.meal.menu = (recipeInput r x y).scalar) ∧
    (∀ j, (v.pairAt i j).moving.prep.anc.form = (recipeInput r x y).left) ∧
    ∀ j, (v.pairAt i j).scalar.prep.anc.form = (recipeInput r x y).right := by
  filter_upwards [uniform_issued_pair r cost S band ε t J cap] with E bound
  intro Z B fin k η α G w U τ T h d Γ fΓ m a policy laws ι fι e M entry v ha inner i x y paid le
  have bothPaid (j : Fin (count Γ m i)) :
      HasInvoices ((v.pairAt i j).seed ha inner) J (r x) (r y) (cost x) (cost y) := by
    let p := v.pairAt i j
    obtain ⟨hm, hw⟩ := p.moving.budget.issued.sign _ _ _ p.move.ready
    obtain ⟨hs, hw'⟩ := p.scalar.budget.issued.sign _ _ _ p.fixed.ready
    have hlog := Real.log_nonneg p.move.ready.one
    obtain ⟨mx, bx, my, by'⟩ := paid j
    exact ⟨⟨rfl, rfl⟩, hm.trans mx, hs.trans my, hw.trans (mul_le_mul_of_nonneg_right bx hlog),
        hw'.trans (mul_le_mul_of_nonneg_right by' hlog),
        capacity Stave.holds.choir a.c.large η, capacity Stave.holds.choir a.c.large p.η'⟩
  have data (j : Fin (count Γ m i)) := bound _ x y (bothPaid j)
  refine ⟨?_, fun j => (data j).1, fun j => (data j).2.1, fun j => (data j).2.2.1,
    fun j => (data j).2.2.2.1⟩
  intro j n
  have both := (data j).2.2.2.2.1 n
  exact ⟨both.2.1 (le j).1, both.2.2 (le j).2⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
