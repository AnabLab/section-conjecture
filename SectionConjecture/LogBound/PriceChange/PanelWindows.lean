import SectionConjecture.LogBound.PriceChange.MarkedPanels
import SectionConjecture.LogBound.PriceChange.PhysicalBanks
import SectionConjecture.LogBound.PriceChange.IssuedChart

/-!
# Signed windows of the marked panels

Trmean 190–222 and Proof-PrescribedRows §§3–4. The marked
program and the physical banks share an arithmetic order.
Read the four signed entries at the same sample of the marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.Panel

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open ArchOutput PriceRows SignedSamples RowLaws InternalSheets CostedLists
open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet Classical

local instance panelWindowsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {w : Regime} {k β ε : ℝ} {n d q l : ℕ} {g : Grouped w k d} [NeZero g.P]
    {z : UnitAddTorus (Fin d)} {Γ R : Type} {m m' : Menu} {t C K ζ : ℝ}
    {r : R → List ℝ} {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ} {hs : 0 < signal k l}
    {endpoint : Fin g.m → ℝ}
    (X : Γ → ℝ) (lift : Fin g.m → Γ)
    (panel : ∀ i, Panel (g.v i) z fit F q hc K hz l hs ε (X (lift i)) (endpoint i))
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (hε : 0 < ε)
    (hβ : ζ + C / √(2 ^ q) ≤ β)
    (he : Flags.rms endpoint ≤ (7 * ε / 128) * signal k l)

local notation "B₀" => pairDesign fit F q hc K hz
local notation "src₀" => Panel.marked X lift panel e hn hε hβ he

/-- The transfer condition for both sample orders holds on every day. -/
theorem marked_Q_mat (j : Fin g.m) (i : (g.v j).ι) : ((src₀).a j).Q.mat i = 1 := rfl

theorem marked_sealed_left (j : Fin g.m) :
    (src₀).u.Sealed (B₀).pair.o (((src₀).a j).A.r false) :=
  (panel j).charts.physical_sealed hs false

theorem marked_sealed_right (j : Fin g.m) :
    (src₀).v.Sealed (B₀).pair.o (((src₀).a j).A.r true) :=
  (panel j).charts.physical_sealed hs true

theorem marked_clip (j : Fin g.m) : ((src₀).a j).A.V (B₀).pair.o = idG :=
  (panel j).charts.physical_clip hs

variable (i : ∀ j, (g.v j).ι)
    {P₀ : Parameters} {ρ : Type} {b : ℕ}
    (x : PriceRows.Arch P₀ b ρ) {M δ y : ℝ} {E : Envelope} {hk : 2 ≤ k}
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ) (s : GrowthBudget L depth)
    (slot : J ↪ Fin (P₀.ordinary + P₀.privateDim)) (wind : J → ℕ+) (shift : J → Circle)
    (u : ∀ a : Fin n, Columns.Charts.Units (panel (labels g e a).1).charts hs
      (i (labels g e a).1) J L)

variable (paid : (physicalBanks (g := g) (p := fun j => (panel j).f)
    (j := fun j => (panel j).j) (fun j => (panel j).charts) hs e i ι S s slot wind shift u).Fits
      hk b l (M + δ / (units hk b l).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M)
    (a : Fin n)

local notation "mark₀" => Prod.fst (labels g e a)
local notation "win₀" => Prod.snd (labels g e a)
local notation "day₀" => i (mark₀)
local notation "c₀" => g.v (mark₀)
local notation "j₀" => Panel.j (panel (mark₀))
local notation "v₀" => Panel.charts (panel (mark₀))
local notation "A₀" => roundedCode (Terms.A (MarkedSource.a src₀ mark₀))
  (marked_sealed_left X lift panel e hn hε hβ he (mark₀))
  (marked_sealed_right X lift panel e hn hε hβ he (mark₀))
  (marked_clip X lift panel e hn hε hβ he (mark₀)) p₀ δ
local notation "T₀" => Terms.T (MarkedSource.a src₀ mark₀)
local notation "F₀" => gridRows (c := P₀) (paid.price false) p₀ hδ C₁ C₂ hy true
local notation "R₀" => gridRows (c := P₀) (paid.price false) p₀ hδ C₁ C₂ hy false
local notation "port₀" => issuedPort (F₀) x
local notation "rel₀" => Columns.Charts.leg v₀ hs (day₀)
local notation "belt₀" => beltP g.P (Board.m (ProductDisks.Chart.w c₀))
local notation "DFT₀" => (dftGate (fun j => g.P * (Board.m (ProductDisks.Chart.w c₀)) j) ⨷ idG :
  belt₀ ◇ Columns.X j₀ ⇝ belt₀ ◇ Columns.X j₀)
local notation "U₀" => (fun o => invG DFT₀ ⨟ Columns.motion j₀ o ⨟ DFT₀)
local notation "strike₀" => (signal k l * y)

set_option maxHeartbeats 400000 in
/-- Read both signs in both orders from the common physical bank.
The unrounded row is the one at the arithmetic label of the program.
The raw motions and last gates need only be evaluated once. -/
theorem marked_windows
    (hbell : (c₀).F.W.bell (day₀) = ⟨(units hk b l).lam, (palette (F₀) x).1.2, .east⟩)
    (hu : ∀ o, AbsoluteGate (port₀).σ (port₀).z ((u a).moving o) ∧
      (invG assocG ⨟ (U₀ o ⨷ idG) ⨟ assocG : belt₀ ◇ (j₀).register ⇝ _).mat (day₀) =
        ((port₀).evalM ((u a).moving o).val).submatrix (rel₀) (rel₀))
    (hlast : ∀ d, LastAt (W := (c₀).F.W) (X := (j₀).register)
      (k := day₀) (n := g.P * (c₀).w.m (day₀)) (port₀) (rel₀) (T₀ d) ((u a).last d)) :
    (Nonempty (MinusWindow (A₀) (win₀) (strike₀) (day₀) (((F₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (A₀) (win₀) (T₀) (strike₀) (day₀) (((F₀).source P₀ true).values x a))) ∧
    (Nonempty (MinusWindow (Reverse.flipComplex (A₀)) (win₀) (strike₀) (day₀)
        (((R₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (Reverse.flipComplex (A₀)) (win₀) (fun d => T₀ (!d)) (strike₀) (day₀)
        (((R₀).source P₀ true).values x a))) := by
  exact (v₀).physical_windows hs (day₀) x (win₀) (T₀) a (paid.price false) p₀ hδ C₁ C₂ hy
    (u a).moving (u a).last (paid.price_rows false a) hbell hu hlast

end
end SectionConjecture.LogBound.PriceChange.Panel
