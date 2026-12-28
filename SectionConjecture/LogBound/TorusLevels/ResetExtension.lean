import SectionConjecture.LogBound.TorusLevels.IssuedDay
import SectionConjecture.LogBound.TorusLevels.OrdinaryOrigin
import SectionConjecture.LogBound.PriceChange.PacketEntries

/-!
# Issued extensions at the actual replica

Trmean 190–222. The marked programs, passive chart and seats precede the choice of
replica. Digit layouts and terminal units belong to the extension at its calendar index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

namespace SeedEstimates.ArchSlice

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance extensionSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates
open BoundaryCosts.Physical
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance extensionRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds
open Groups Puiseux FullRows LeafGates ArchOutput OperandSheets CostedLists PriceRows


open MarkedCatalogue

/-- The order, chart and number field are those of the issued occurrence.
The variables for the terminal budget and the width belong to this replica. -/
structure ResetExtension {F : OccurrenceFormat} {k J α : ℝ} {A : Type} [Fintype A]
    {B : Type} (index : A ≃ B) (x : B → F.Entry k J α) (route : DayRoute F x)
    (m nRaw W : ℕ) [NeZero W] (sizes : ℕ → ℕ) [∀ z, NeZero (sizes z)]
    {N : ℕ} (order : Fin N ≃ A × Fin W) where
  mode : Reg ℕ
  issued : A → ResetEntry k J α F.η (m + 3) mode nRaw F.m F.m' F.r F.Y F.L
  same : ∀ a, (issued a).data = (x (index a)).data
  chart : ∀ a, HEq (issued a).chart (x (index a)).chart
  axes : ∀ a, (issued a).axes = (x (index a)).axes
  reset : ∀ a, HEq (issued a).reset (x (index a)).reset
  field_eq : route.K = F.L
  φ : F.L →+* qbar
  embedding : HEq route.φ φ
  last : GrowthBudget F.L route.p
  t : ℝ
  fit : Fits (Sum.elim (pairSites k F.m F.m') F.r) t
  tree : SignalTerms.Tree F.R
  q : ℕ
  C : ℝ
  hc : 0 < C
  K : ℝ
  ζ : ℝ
  hz : 0 < ζ

/-- Compile at the original address, with the two actual last actions. -/
def ResetExtension.bank {F : OccurrenceFormat} {k J α : ℝ} {A : Type} [Fintype A]
    {B : Type} {index : A ≃ B} {x : B → F.Entry k J α} {route : DayRoute F x}
    {m nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ A × Fin W}
    (u : ResetExtension index x route m nRaw W sizes order) :=
  ResetEntry.banks W sizes u.fit u.tree u.q u.hc u.K u.hz u.φ route.S u.last
    route.slot route.wind route.shift order u.issued

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
