import SectionConjecture.LogBound.PriceChange.BeltRowPrices
import SectionConjecture.LogBound.PriceChange.HReset
import SectionConjecture.LogBound.PriceChange.ResetLast

/-!
# Replay an issued row at its original ordinals

Trchoice 371–425 and trsync 100–131. The cost witnesses below
supply terminal actions at a given length. The charts, marked rows
and assignment of the windows are kept as parameters.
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

local instance replayWindowSky : InterpolationSystem := recovery.sky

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
    {R : Type} {m m' : Menu}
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
    (φ : L →+* qbar)
    {depth : Y → ℕ+} (S : Y → ℝ)
    {c₀ : RowLaws.Parameters}

variable (ξ ax : Bool ↪ Y)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The two preparations, with their common capacity and the
prices of the marked readings at this length. -/
structure WindowEntries (hk : 2 ≤ k) (j : ℕ) (cap δ : ℝ) (env : Envelope) where
  allowance : ℕ
  space : HSlots.EnvFits (bank₀) hk i j (cap + δ / (units hk i j).R) allowance env
  positive : 0 < N
  levels : ∀ y, 0 < S y
  moves : ℝ
  scalar : ℝ
  first : HSlots.EntryCosts (fun x =>
    ((p x).moving.chartBudget η (b x) φ n i).rename (Function.Embedding.refl _) depth)
    S (ax false) k i j moves
  second : HSlots.EntryCosts (fun _ : A =>
    (s.scalarBudget φ n i (s.P.cutback s.d)).rename ξ depth) S (ξ false) k i j scalar

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The actual terminal actions and their charge at a fixed window order. -/
structure WindowCharge (hk : 2 ≤ k) (j : ℕ) (cap δ : ℝ) (env : Envelope)
    extends WindowEntries v η s n M P d fit F q hc K hz D hw i p b φ S ξ ax
      (N := N) (depth := depth) hk j cap δ env where
  units₀ : A → Air Y L (M i × scalarPage s n i)
  last : GrowthBudget L depth
  endCost : ℝ
  pit : VolumeComparison.tick i * (5 * last.pit S) ≤ signal k j * endCost
  fits : moves + scalar + endCost ≤ env.F
  terminal : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ
  carries : ∀ x z, last.Carries (terminal x z)


variable {v η s n M P d fit F q hc K hz D hw i p b φ S ξ ax}
    {hk : 2 ≤ k} {j : ℕ} {cap δ : ℝ} {env : Envelope}

variable (entries : WindowEntries v η s n M P d fit F q hc K hz D hw i p b φ
    (depth := depth) S ξ ax (N := N) hk j cap δ env)

/-- The second list pays only its two preparations. -/
def WindowEntries.inside (room : entries.moves + entries.scalar ≤ env.F) :
    WindowCharge v η s n M P d fit F q hc K hz D hw i p b φ
      (depth := depth) S ξ ax (N := N) hk j cap δ env where
  toWindowEntries := entries
  units₀ := fun _ => 1
  last := 0
  endCost := 0
  pit := by simp [GrowthBudget.pit]
  fits := by simpa only [add_zero] using room
  terminal := fun _ _ => 1
  carries := fun _ _ => GrowthBudget.carries_one _

local notation "design₀" => pairDesign fit F q hc K hz

set_option maxHeartbeats 400000 in
/-- Read the terminal at the first projection of the window order.
Both the unit and the output permutation therefore follow the original
ordinal when that ordinal occurs at several windows. -/
def WindowEntries.lead (order : Fin N ≃ A × Fin P) (reset : A → Equiv.Perm v.Y)
    (u : A → Air Y L (M i × scalarPage s n i))
    (fare : GrowthBudget L depth) (paid : ∀ a, fare.Carries (u a))
    (pit : VolumeComparison.tick i * (5 * fare.pit S) ≤ signal k j * 1)
    (room : entries.moves + entries.scalar + 1 ≤ env.F) :
    WindowCharge v η s n M P d fit F q hc K hz D hw i p b φ
      (depth := depth) S ξ ax (N := N) hk j cap δ env where
  toWindowEntries := entries
  units₀ := u
  last := fare
  endCost := 1
  pit := pit
  fits := room
  terminal := FixedPorts.issuedReset (v.page η n) M (scalarPage s n) i P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) t (VolumeComparison.tick i)
    (fun f => u (order f).1)
    (fun f => v.activeReset η n i (reset (order f).1))
  carries := by
    apply FixedPorts.issuedReset_carries
    exact fun _ => paid _

/-- Read a paid bank without changing its alphabet or its ordinals.
The route and field tests concern the given marks of the issue. -/
def WindowCharge.rows
    (payment : WindowCharge v η s n M P d fit F q hc K hz D hw i p b φ
      (depth := depth) S ξ ax (N := N) hk j cap δ env)
    (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    (slot : Y ↪ Fin (c₀.ordinary + c₀.privateDim)) (wind : Y → ℕ+) (shift : Y → Circle)
    (order : Fin N ≃ A × Fin P) (axis : ∀ a, (b a).axis = ax)
    (he : ∀ a, depth = (b a).e)
    (routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ a y, ((p a).moving.r y).InputsOver φ)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he' : depth ∘ ξ = CompositeHeights.mesh s.P.e) :
    BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env :=
  BeltRows.ofPrices v η s n M P d hm hm' fit F q hc K hz D hw i p b φ
    payment.units₀ S payment.last (c₀ := c₀) slot wind shift order ξ
    payment.space payment.positive payment.levels ax axis payment.first payment.second
    payment.pit payment.fits payment.terminal he routes inputs family hr own cover he' payment.carries

end Last
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
