import SectionConjecture.LogBound.PriceChange.BeltTicketRates
import SectionConjecture.LogBound.PriceChange.BeltPosition
import SectionConjecture.LogBound.PriceChange.ArcTerminal

/-!
# Charge the registered H rows at the two packet heights

Trchoice 61–107. The common list uses the common height. On the arc the
origin estimate for the moving term works at height one. The scalar cusp
lies in the shared list and uses the ordinary height. The extra regular
steps change only the offset of their budget.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

attribute [local instance] beltPositionSky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C₁ ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C₁) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}
    {Δ : Type}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {r₀ : ℕ} {α₀ charge : ℝ}
    (b : RoleSlots.BeltAxes Δ c₀.ordinary c₀.privateDim r₀ α₀ charge)
    (σ : ℝ)

variable {b σ}

open RoleSlots Arith
open CompositeHeights (Airy)
open PriceChange.TerminalBudget

variable {I₀ J₀ L₀ : Type} [Fintype I₀] [Fintype J₀] [Fintype L₀]
    (table : PacketTable I₀ J₀ L₀) (pool : I₀) {d₀ : ℕ} {H : ℝ}
    (charged : s.P.Charged d₀ H (table.pools pool))
    (read : a.A → Σ x : HRead v, x.moving.Chart a.Y)
    (issued : ∀ x, (⟨a.p x, a.b x⟩ : Σ r : HRead v, r.moving.Chart a.Y) = read x)

include charged issued in
/-- The same bound applies to all copies of a given lift. -/
theorem inside_cover {X : ℝ} (hx : 1 ≤ X) (hle : H ≤ X)
    (major : Airy qbar)
    (pay : table.rates.Covers k ((Emb.mean qbar major.val + 1) / X))
    (bound : ∀ z x, SeedLines.AxisBound v z major (read x)) (z : a.Y) :
    table.rates.Covers k ((a.pointCharge.slope z + 1) / X) ∧
    table.rates.Covers k ((a.seedCharge.slope z + 1) / X) :=
  ⟨a.moving_of_readings table.rates z hx major read issued (bound z) pay,
    a.scalar_rate table pool charged z hx fun _ => hle⟩

include charged issued in
/-- At the clock, the scalar term has zero slope. At any other position
the same origin estimate bounds the moving term at the larger height. -/
theorem lead_cover (pos : a.Position b σ (Function.Embedding.refl _) shared)
    {X : ℝ} (hx : 1 ≤ X) (hle : H ≤ X)
    (major : Airy qbar)
    (pay : table.rates.Covers k ((Emb.mean qbar major.val + 1) / 1))
    (bound : ∀ z x, SeedLines.AxisBound v z major (read x)) (z : a.Y) :
    let T := if z = pos.order RoleSlots.time then (1 : ℝ) else X
    table.rates.Covers k ((a.pointCharge.slope z + 1) / T) ∧
    table.rates.Covers k ((a.seedCharge.slope z + 1) / T) := by
  intro T
  have one : 1 ≤ T := by
    dsimp [T]
    split
    · exact le_rfl
    · exact hx
  constructor
  · obtain ⟨l, hl⟩ := a.moving_of_readings table.rates z le_rfl major read issued (bound z) pay
    exact ⟨l, (div_le_div_of_nonneg_left
      (add_nonneg (a.pointCharge.slope_nonneg z) zero_le_one) one_pos one).trans hl⟩
  · refine a.scalar_rate table pool charged z one ?_
    intro he
    have hne : z ≠ pos.order RoleSlots.time := by
      intro eq
      exact time_not_shared (RoleSlots.scalar false) (pos.order.injective
        (eq.symm.trans (he.trans (pos.scalar false).symm)))
    dsimp only [T]
    rw [ite_eq_right hne]
    exact hle

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
