import SectionConjecture.LogBound.PriceChange.Routing

/-!
# Charging all the windows in the physical order

Trmean 190–222. The heat and size are properties of a marking.
Only payment for its particular row depends on the window.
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

local instance panelPaymentSky : InterpolationSystem := recovery.sky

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

/-- Assemble the paid rows in the same order as the physical program. -/
theorem paid_physical {b : ℕ} {M D : ℝ} {E : Envelope} (hk : 2 ≤ k)
    (hn : 0 < n) (hd : ∀ a, 0 < S a)
    (hp : tick b * (5 * s.pit S) ≤ signal k l * E.F)
    (hl : ((B₀).pair.letters : ℝ) + 2 ≤ E.F)
    (hm : (B₀).pair.scoreBound + M ≤ E.F)
    (hD : 8 * D + 2 ≤ E.F)
    (hb : ∀ a, (((v a).code hs).bank (i a)).Heated (units hk b l) E.F ∧
      (j a).SizedAt (i a) b l D)
    (hU : ∀ a, ((u a).row ((window) a)).Paid s) :
    (rows₀).Fits hk b l M E :=
  ⟨hn, hd, hp, hl, hm, fun a => (hb ((mark) a)).1,
    ⟨D, hD, fun a => (hb ((mark) a)).2⟩, hU⟩

end
end SectionConjecture.LogBound.PriceChange
