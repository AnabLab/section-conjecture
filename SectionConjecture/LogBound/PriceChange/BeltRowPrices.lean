import SectionConjecture.LogBound.PriceChange.LastRowsPaid
import SectionConjecture.LogBound.TorusLevels.LabelPrices
import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.PriceChange.RcvStore

/-!
# Collect a paid H list with its prescribed terminal actions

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

local instance beltOfPricesSky : InterpolationSystem := recovery.sky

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

/-- Build the registered row from the common envelope, the two separate cusp
bounds and the cost of the terminal actions at the original positions. -/
def BeltRows.ofPrices
    {hk : 2 ≤ k} {j m₀ : ℕ} {cap δ : ℝ} {env : Envelope}
    (en : HSlots.EnvFits (bank₀) hk i j (cap + δ / (units hk i j).R) m₀ env)
    (hN : 0 < N) (hS : ∀ y, 0 < S y) (ax : Bool ↪ Y) (axis : ∀ a, (b a).axis = ax)
    {C₁ C₂ C₃ : ℝ}
    (ma : HSlots.EntryCosts (fun x =>
      ((p x).moving.chartBudget η (b x) φ n i).rename (Function.Embedding.refl _) depth)
      S (ax false) k i j C₁)
    (sa : HSlots.EntryCosts (fun _ : A =>
      (s.scalarBudget φ n i (s.P.cutback s.d)).rename ξ depth) S (ξ false) k i j C₂)
    (hp : VolumeComparison.tick i * (5 * last.pit S) ≤ signal k j * C₃)
    (room : C₁ + C₂ + C₃ ≤ env.F)
    (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (he : ∀ a, depth = (b a).e)
    (routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ a y, ((p a).moving.r y).InputsOver φ)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he' : depth ∘ ξ = CompositeHeights.mesh s.P.e)
    (ht : ∀ x z, last.Carries (T x z)) :
    BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env where
  A := A
  Y := Y
  L := L
  p := p
  b := b
  φ := φ
  u := u
  depth := depth
  S := S
  last := last
  slot := slot
  wind := wind
  shift := shift
  order := order
  ξ := ξ
  T := T
  ax := ax
  axis := axis
  order_eq := he
  routes := routes
  inputs := inputs
  cover := cover
  mesh := he'
  paid := by
    have hs := (signal_pos (one_lt_two.trans_le hk) j).le
    have pit := (GroupBudget.pit_of_nonneg _ _ last (ax false) (ξ false)
      ma.axis sa.axis ma.pit sa.pit hp (mul_nonneg hs ma.nonneg)
      (mul_nonneg hs sa.nonneg)).trans (mul_le_mul_of_nonneg_left room hs)
    refine ⟨hN, hS, pit, (add_le_add (Nat.cast_le.mpr en.letters) le_rfl).trans en.room,
      en.margin, fun _ => en.heat, ?_, ?_⟩
    · obtain ⟨r₀, hr₀, size⟩ := en.size
      exact ⟨r₀, hr₀, fun _ => size⟩
    · exact lastRows_paid v η s n M P d hm hm' fit F q hc K hz D hw i p b φ u S last slot
        wind shift order ξ T he routes inputs family hr own cover he' ht

end Last
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
