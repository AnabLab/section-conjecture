import SectionConjecture.LogBound.PriceChange.ChartOffsets
import SectionConjecture.LogBound.PriceChange.BeltDepths

/-!
# Offsets of the two H charges before choosing a day

Trchoice 34–107. The offsets of both suprema can be computed from the finite list
of gate fares. Neither number depends on the coefficient field used to install the
bank, the palette of phases, or the arithmetic day.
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

local instance offsetAtBeltsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid Topology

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

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
open Arith

/-- The maximum over the marked wires is taken at each place, before summation. -/
def wireOffset {A : Type} [Fintype A] (p : A → HRead v) : ℝ :=
  ∑' b : Option Nat.Primes, Finset.univ.fold max 0 fun x : A =>
    (factors v.prep.pile : ℝ) *
      Finset.univ.fold max 0 fun z => ((p x).moving.r z).gateFare.2.envelope.choose b

/-- The same scalar gate runs on every mark. The fold includes the empty case. -/
def scalarOffset (s : Program k η' J α) (A : Type) [Fintype A] : ℝ :=
  ∑' b : Option Nat.Primes, Finset.univ.fold max 0 fun _ : A =>
    (factors s.prep.pile : ℝ) * (s.P.fare s.o s.d).2.envelope.choose b

/-- Installation at any arithmetic day keeps the original wire offset. -/
theorem pointCharge_offset : a.pointCharge.offset = wireOffset a.p := by
  unfold wireOffset
  apply offset_of_constant
  intro b σ
  rw [pointCharge, maximum_b]
  congr 1
  funext x
  rw [GrowthBudget.rename_b, Moving.chartBudget, Moving.Chart.budget, GrowthBudget.dilate_b,
    maximum_b]
  rfl

/-- The second offset uses the chosen program and the same set of marks. -/
theorem seedCharge_offset : a.seedCharge.offset = scalarOffset s a.A := by
  unfold scalarOffset
  apply offset_of_constant
  intro b σ
  rw [seedCharge, maximum_b]
  rfl

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
