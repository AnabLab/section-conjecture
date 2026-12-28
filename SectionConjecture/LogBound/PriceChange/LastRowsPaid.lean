import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.PriceChange.RcvStore

/-!
# Payment of each physical window on a collected H list

See trmean 23–35 and 190–206, and addendum Propositions 40 and 42.
The two lists have different alphabets. On either list use the same cutback budget
on every window, retaining the actual terminal action at that position.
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

local instance lastRowsPaidSky : InterpolationSystem := recovery.sky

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
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

section Last

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {N : ℕ} {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {c₀ : RowLaws.Parameters} (slot : Y ↪ Fin (c₀.ordinary + c₀.privateDim))
    (wind : Y → ℕ+) (shift : Y → Circle)
    (order : Fin N ≃ A × Fin P)

variable (ξ : Bool ↪ Y)

set_option maxHeartbeats 400000 in
/-- Both physical charges on each original window, at the actual price of the rows. -/
theorem lastRows_paid
    (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (he : ∀ a, depth = (b a).e)
    (routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ a y, ((p a).moving.r y).InputsOver φ)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he' : depth ∘ ξ = CompositeHeights.mesh s.P.e)
    (ht : ∀ x z, last.Carries (T x z)) (x : Fin N) :
    let A₀ := lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i p b
      φ u S last slot wind shift order ξ T
    (A₀.row x).Paid A₀.s := by
  intro A₀
  constructor
  · intro l
    let a := (order x).1
    have stored := hLetter_stored v η s n M P d hm hm' fit F q hc K hz D hw i p b
      (fun _ => ξ) φ last a (he a) he'
      ((p a).moving.chart_stored η (b a) φ n i (routes a) (inputs a) hm)
      (s.scalar_stored φ n i family hr own cover hm') l
    have paid := PointLeaf.carries_point stored
    rw [hLetter_point v η s n M P d hm hm' fit F q hc K hz D hw i p b
      (fun _ => ξ) φ a l] at paid
    exact paid
  · intro z
    exact (ht x z).up (GroupBudget.last_le
      (fun a => ((p a).moving.chartBudget η (b a) φ n i).rename (Function.Embedding.refl _) depth)
      (fun _ : A => (s.scalarBudget φ n i (s.P.cutback s.d)).rename ξ depth) last)

end Last
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
