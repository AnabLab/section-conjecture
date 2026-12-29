import SectionConjecture.LogBound.PriceChange.CompilePanel

/-!
# One fresh mode per transport

Pojunction 126–131, trmean 81–88 and Proof-OrdinaryRun §§1–2.
The first Taylor register pays for one step. Each additional
independent step adds a fresh register on the left. Every fixed
number of steps has zero rate and fits the same full mask.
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

local instance modesSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance modesRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {k : ℝ} (c : GateScale k) [c.fuel.Policy]

/-- Right-associated product with one register for the first
step and another one for every subsequent independent step. -/
def modes (H : Safe c.pod.C.mood) : ℕ → Safe c.pod.C.mood
  | 0 => H
  | n + 1 => H ◇ modes H n

variable (H : Safe c.pod.C.mood)

theorem modes_ok (ho : c.fuel.Bin.ok H) (hw : H.post.Warm) (hr : H.post.HasRate 0) (n : ℕ) :
    c.fuel.Bin.ok (modes c H n) ∧ (modes c H n).post.Warm ∧ (modes c H n).post.HasRate 0 := by
  induction n with
  | zero => exact ⟨ho, hw, hr⟩
  | succ n ih =>
    refine ⟨c.fuel.Bin.pair ho ih.1, hw.pair ih.2.1, ?_⟩
    have h := hr.pair ih.2.2
    rw [add_zero] at h
    exact h

variable {L : ℕ} (orders : SharedOrders k L) (r : ℕ)

local instance width (i : ℕ) : NeZero (Calendar.width orders r i) :=
  ⟨(Calendar.positive orders).ne'⟩

abbrev transportModes (n : ℕ) : Safe c.pod.C.mood :=
  modes c (safeMode c.pod (Calendar.width orders r)) n

omit [c.fuel.Policy] in
/-- Each additional independent step contributes one factor of the width. -/
theorem transportModes_card (n i : ℕ) :
    Fintype.card ((transportModes c orders r n).post i) =
      Calendar.width orders r i ^ (n + 1) := by
  induction n with
  | zero =>
    change Fintype.card (Fin (Calendar.width orders r i)) = _
    rw [Fintype.card_fin, pow_one]
  | succ n ih =>
    change Fintype.card (Fin (Calendar.width orders r i) ×
      (transportModes c orders r n).post i) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih]
    exact (pow_succ' _ _).symm

end
end SectionConjecture.LogBound.PriceChange
