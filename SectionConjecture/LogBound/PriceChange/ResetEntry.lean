import SectionConjecture.LogBound.PriceChange.ResetEquality
import SectionConjecture.LogBound.PriceChange.ArrayField

/-!
# Identifying the actual entries of a reset bank

Trmean 190–222. Identify the two original programs before installing the
charts. The arithmetic comparison then uses the digit layout and the two
last actions at that same entry of the packet.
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
open scoped Alphabet Classical

local instance resetEntrySky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

/-- Both prepared programs of one occurrence, including the
index types that may vary between lifts and frame choices. -/
structure EntryPrograms (k J α : ℝ) where
  B : Type
  [fin : Fintype B]
  ι : B → Type
  [small : ∀ z, Finite (ι z)]
  moving : Moving ι k J α
  η' : ℝ
  scalar : Program k η' J α

attribute [instance] EntryPrograms.fin EntryPrograms.small

variable {k J α η' : ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    (p : Moving ι k J α) (s : Program k η' J α)

/-- Forget all choices made after the two programs. -/
def entryPrograms : EntryPrograms k J α := ⟨B, ι, p, η', s⟩

/-- Information about the coefficient field of this exact occurrence. -/
def EntryPrograms.Over (x : EntryPrograms k J α) (φ : L →+* qbar) : Prop :=
  (↑x.moving.routeTest ⊆ Set.range φ) ∧
  (↑x.scalar.o.2.1 ⊆ Set.range φ) ∧
  ∀ j, (x.moving.r j).InputsOver φ

/-- The data read at one mark. The terminal unit and the reset
permutation are indexed by the pages of these very programs. -/
structure ResetEntry (k J α η : ℝ) (n : ℕ) (M : Reg ℕ) (i : ℕ)
    (m m' : Menu) {R : Type} (r : R → List ℝ) (Y L : Type)
    [Fintype Y] [Field L] [NumberField L] where
  data : EntryPrograms k J α
  left : data.moving.prep.meal.menu = m
  right : data.scalar.prep.meal.menu = m'
  digits : DigitLayout (data.moving.page η n) M (scalarPage data.scalar n) (pairSites k m m') r
  warm : ((data.moving.page η n).prod (M.prod (scalarPage data.scalar n))).Dyadic
  chart : data.moving.Chart Y
  axes : Bool ↪ Y
  terminal : Air Y L (M i × scalarPage data.scalar n i)
  reset : Equiv.Perm data.moving.Y

variable {η : ℝ} {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type} {r : R → List ℝ}

/-- Record an entry without reindexing its moving or scalar preparation. -/
def resetEntry (hm : p.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    (D : DigitLayout (p.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((p.page η n).prod (M.prod (scalarPage s n))).Dyadic) (b : p.Chart Y)
    (χ : Bool ↪ Y) (u : Air Y L (M i × scalarPage s n i)) (ρ : Equiv.Perm p.Y) :
    ResetEntry k J α η n M i m m' r Y L :=
  ⟨entryPrograms p s, hm, hm', D, hw, b, χ, u, ρ⟩

variable {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ)
    (last : GrowthBudget L depth) {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+)
    (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)

set_option maxHeartbeats 400000 in
/-- Compile the two actions and the price from a single family. -/
def ResetEntry.banks (x : A → ResetEntry k J α η n M i m m' r Y L) :
    Banks (pairDesign fit F q hc K hz) N o :=
  arithmeticResetBanks η (fun j => (x j).data.moving) (fun j => (x j).data.scalar)
    n M P d (fun j => (x j).left) (fun j => (x j).right) fit F q hc K hz
    (fun j => (x j).digits) (fun j => (x j).warm) i (fun j => (x j).chart)
    (fun j => (x j).axes) φ (fun j => (x j).terminal) S last slot wind shift order
    (fun j => (x j).reset)

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
