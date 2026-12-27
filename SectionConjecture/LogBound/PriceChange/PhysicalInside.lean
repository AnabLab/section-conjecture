import SectionConjecture.LogBound.PriceChange.PanelPayment
import SectionConjecture.LogBound.PriceChange.InternalPit

/-!
# Paying the internal H comparison

Trmean 190–202. The internal bank keeps the two moving actions
at each window and allows new depths for the ordinary test.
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

local instance insideBankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open ArchOutput PriceRows SignedSamples RowLaws InternalSheets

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
local notation "mark" => fun a => Prod.fst (labels g e a)
local notation "window" => fun a => Prod.snd (labels g e a)

variable (u : ∀ a : Fin n, Columns.Charts.Units (v (labels g e a).1) hs
  (i (labels g e a).1) J L)

local notation "rows₀" => @physicalBanks w k d n o z g inferInstance p R m m' q
  t C ζ r fit F hc K hz j v l hs e i J L inferInstance inferInstance inferInstance
  depth ι S s slot wind shift u

open OperandCosts

/-- Reprice the same physical bank without the terminal actions. -/
def physicalInside (T : J → ℝ) (q₀ : GrowthBudget L depth) : Inside (rows₀) :=
  ⟨T, q₀⟩

/-- The internal test only needs the motion of the two input terms. -/
theorem physicalInside_paid (T : J → ℝ) (q₀ : GrowthBudget L depth)
    {b : ℕ} {E : Envelope} (hk : 2 ≤ k) (hd : ∀ a, 0 < T a)
    (hp : tick b * (5 * q₀.pit T) ≤ signal k l * E.F)
    (hU : ∀ a o, q₀.Carries ((u a).moving o)) :
    (physicalInside v hs e i ι S s slot wind shift u T q₀).Paid hk b l E :=
  ⟨hd, hp, hU⟩

end
end SectionConjecture.LogBound.PriceChange
