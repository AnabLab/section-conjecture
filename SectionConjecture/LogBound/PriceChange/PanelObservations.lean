import SectionConjecture.LogBound.PriceChange.PanelWindows
import SectionConjecture.LogBound.PriceChange.BankUnits

/-!
# The four observations of a paid panel

Trmean 190–222. Keep the arithmetic row, window and price
fixed while using one reading of the physical units.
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

local instance observationsSky : InterpolationSystem := recovery.sky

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
local notation "strike₀" => (signal k l * y)

/-- Both signed pairs at the actual forward and reverse grid values. -/
def Observations : Prop :=
    (Nonempty (MinusWindow (A₀) (win₀) (strike₀) (day₀) (((F₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (A₀) (win₀) (T₀) (strike₀) (day₀) (((F₀).source P₀ true).values x a))) ∧
    (Nonempty (MinusWindow (Reverse.flipComplex (A₀)) (win₀) (strike₀) (day₀)
        (((R₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (Reverse.flipComplex (A₀)) (win₀) (fun d => T₀ (!d)) (strike₀) (day₀)
        (((R₀).source P₀ true).values x a)))

set_option maxHeartbeats 400000 in
/-- The physical gate reading at the forward port supplies all four
signed observations when the panel uses this same terminal action. -/
theorem observations_of_read
    (G : (j₀).M ◇ (c₀).Y.post ⇝ (j₀).M ◇ (c₀).Y.post)
    (hG : (panel (mark₀)).T = fun b => if b then idG else (idG ⨷ G) ⨷ idG)
    (hbell : (c₀).F.W.bell (day₀) = ⟨(units hk b l).lam, (palette (F₀) x).1.2, .east⟩)
    (hread : (u a).ReadAt (port₀) G) :
    Observations X lift panel e hn hε hβ he i x ι S s slot wind shift u paid p₀ hδ C₁ C₂ hy a := by
  refine marked_windows X lift panel e hn hε hβ he i x ι S s slot wind shift u paid p₀ hδ C₁ C₂ hy a
    hbell hread.1 ?_
  intro b
  change LastAt (W := (c₀).F.W) (X := (j₀).register)
    (k := day₀) (n := g.P * (c₀).w.m (day₀)) (port₀) (Columns.Charts.leg v₀ hs (day₀))
    ((panel (mark₀)).T b) ((u a).last b)
  rw [hG]
  exact hread.2 b

end
end SectionConjecture.LogBound.PriceChange.Panel
