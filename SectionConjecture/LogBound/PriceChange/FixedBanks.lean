import SectionConjecture.LogBound.PriceChange.FixedWindow
import SectionConjecture.LogBound.PriceChange.PhysicalBanks

/-!
# Banking preassigned rows

Trmean 190–222 and Proof-PrescribedRows §§3–4. Keep the field,
variables, depths and price fixed while identifying each register,
its bank and the two rows at that address in one equality.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open scoped Classical

local instance fixedBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open ArchOutput PriceRows SignedSamples RowLaws InternalSheets

namespace FixedPorts

section

variable {D : Design} {n o : ℕ} {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ) (s : GrowthBudget L depth)
    (slot : J ↪ Fin o) (wind : J → ℕ+) (shift : J → Circle)

/-- Assemble an arithmetic instruction without a chart or price sample. -/
def assemble (rows : Fin n → Packed D J L) : Banks D n o where
  L := J
  K := L
  e := depth
  ι := ι
  S := S
  s := s
  slot := slot
  wind := wind
  shift := shift
  X a := (rows a).1
  ports a := (rows a).2.1
  B a := (rows a).2.2.1
  row a := (rows a).2.2.2

end

open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open MarkedCatalogue CostedLists ThermalPrice
open scoped Alphabet

variable {w : Regime} {k : ℝ} {d n o : ℕ} {z : UnitAddTorus (Fin d)}
    {g : Grouped w k d} [NeZero g.P] {p : ∀ i, Factors (g.v i)}
    {R : Type} {m m' : Menu} {q : ℕ} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {j : ∀ i, Columns (p i) z m m' R q}
    (v : ∀ i, (j i).Charts fit F hc K hz) {l : ℕ} (hs : 0 < signal k l)
    (e : Fin n ≃ Fin g.n) (i : ∀ a, (g.v a).ι)
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ) (s : GrowthBudget L depth)
    (slot : J ↪ Fin o) (wind : J → ℕ+) (shift : J → Circle)

local notation "B₀" => pairDesign fit F q hc K hz

variable (u : ∀ a : Fin n, Columns.Charts.Units (v (labels g e a).1) hs
  (i (labels g e a).1) J L)

/-- The single-row comparison suffices even when the underlying
registers of the two constructions are only propositionally equal. -/
theorem physical_eq (rows : Fin n → Packed (B₀) J L)
    (h : ∀ a, pack ((u a).row (labels g e a).2) = rows a) :
    physicalBanks v hs e i ι S s slot wind shift u = assemble ι S s slot wind shift rows := by
  rw [← funext h]
  rfl

end FixedPorts
end
end SectionConjecture.LogBound.PriceChange
