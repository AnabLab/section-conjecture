import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.PriceChange.HTemplate
import SectionConjecture.LogBound.PriceChange.EndpointInputs

/-!
# Local convergence certificates for a registered H row

Trmean 190–268. The continuation along a moving path uses a strict
certificate for its moving series at the given embedding. The stationary
series only use the two reference arguments at this embedding.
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

local instance beltRatesSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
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
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {N : ℕ}

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j : ℕ} {cap δ strike : ℝ} {env : Envelope}
    {ι₀ : Type}

/-- On this embedding the moving page may use another certificate for the
same formal series. Only the coefficient field and orders must be unchanged. -/
def BeltRows.MovingAt
    (row : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (τ : qbar →+* ℂ) : Prop :=
  ∀ a : row.A, ∃ price : GrowthBudget row.L row.depth,
    (∀ c, Stored row.φ price
      ((hLetter v η s n M P d hm hm' fit F q hc K hz D hw i
        row.p row.b (fun _ => row.ξ) a c).gM)) ∧
    ∀ y, price.h none (τ.comp row.φ) y < row.S y

/-- Only the two stationary coordinates of the reference row are used. -/
def BeltRows.ScalarAt
    (row : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (τ : qbar →+* ℂ) : Prop :=
  ∀ y, (s.scalarBudget row.φ n i (s.P.cutback s.d)).h none (τ.comp row.φ) y ≤ row.S (row.ξ y)


variable (row : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (τ : qbar →+* ℂ)

set_option maxHeartbeats 400000 in
/-- The scalar reference is valid at every embedding covered by the
Tate ink estimate. The other scalar coordinate has zero slope. -/
theorem BeltRows.scalarAt_of_ink
    (h : s.P.w.s (Arith.Emb.ofCompleted none τ) ≤ row.S (row.ξ false)) :
    row.ScalarAt τ := by
  intro y
  rw [Program.scalarBudget, GrowthBudget.dilate_h]
  cases y
  · change zeroOn ({true} : Finset Bool)
      (s.P.w.s.press row.φ (Arith.Emb.ofCompleted none (τ.comp row.φ))) false ≤ _
    rw [zeroOn_of_not_mem (by simp)]
    exact (s.P.w.s.press_le_comp (p := none) row.φ τ).trans h
  · rw [CuspBudget.wire_zero]
    exact (row.paid.depth _).le

/-- A local convergence certificate over the registered coefficient field. -/
def HRead.LocalData (x : Σ p : HRead v, p.moving.Chart row.Y) : Prop :=
  ∃ price : GrowthBudget row.L row.depth,
    (∀ c, Stored row.φ price
      ((hLetter v η s n M P d hm hm' fit F q hc K hz D hw i
        (fun _ : Unit => x.1) (fun _ => x.2) (fun _ => row.ξ) () c).gM)) ∧
    ∀ y, price.h none (τ.comp row.φ) y < row.S y

/-- Check convergence separately at each original entry. -/
theorem BeltRows.movingAt_of_local
    (h : ∀ a, HRead.LocalData row τ ⟨row.p a, row.b a⟩) :
    row.MovingAt τ :=
  fun a => h a


theorem HRead.localData_of_price (x : Σ p : HRead v, p.moving.Chart row.Y)
    (routes : ↑x.1.moving.routeTest ⊆ Set.range row.φ)
    (inputs : ∀ j, (x.1.moving.r j).InputsOver row.φ)
    (order : row.depth = x.2.e)
    (hlt : ∀ y, (x.1.moving.chartBudget η x.2 row.φ n i).h none (τ.comp row.φ) y < row.S y) :
    HRead.LocalData row τ x :=
  collected_moving_price v η s n M P d hm hm' fit F q hc K hz D hw i
    (fun _ : Unit => x.1) (fun _ => x.2) row.φ row.S row.ξ τ ()
    routes inputs order hlt

/-- The special case where the bank itself already has the required
slope gap at all coordinates. -/
theorem BeltRows.Strict.local_prices (h : row.Strict τ) :
    row.MovingAt τ ∧ row.ScalarAt τ := by
  refine ⟨fun a => ?_, collected_scalar_slope v η s n i row.p row.b row.φ row.S row.last
    row.ξ τ row.first h⟩
  have hlt := (hChart_strict v η s n i row.p row.b row.φ row.last row.ξ a
    (place := none) τ (r₀ := row.S) h).1
  exact collected_moving_price v η s n M P d hm hm' fit F q hc K hz D hw i row.p row.b
    row.φ row.S row.ξ τ a (row.routes a) (row.inputs a) (row.order_eq a) hlt

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
