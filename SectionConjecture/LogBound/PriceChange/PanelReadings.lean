import SectionConjecture.LogBound.PriceChange.PanelObservations

/-!
# Reading the selected port

Trmean 190–222. Fix the label before identifying its terminal action.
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

local instance batchReadSky : InterpolationSystem := recovery.sky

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
    (u : ∀ j : Fin g.m, Columns.Charts.Units (panel j).charts hs (i j) J L)

variable (paid : (physicalBanks (g := g) (p := fun j => (panel j).f)
    (j := fun j => (panel j).j) (fun j => (panel j).charts) hs e i ι S s slot wind shift (fun a => u (labels g e a).1)).Fits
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

/-- Read the terminal unit at the marking, before it is repeated
across the windows of that marking. -/
def Readings : Prop :=
  ∀ j, ∃ G : (panel j).j.M ◇ (g.v j).Y.post ⇝ (panel j).j.M ◇ (g.v j).Y.post,
    (panel j).T = (fun b => if b then idG else (idG ⨷ G) ⨷ idG) ∧
    (g.v j).F.W.bell (i j) = ⟨(units hk b l).lam, (palette (F₀) x).1.2, .east⟩ ∧
    (u j).ReadAt (port₀) G

set_option maxHeartbeats 400000 in
theorem Readings.observations
    (h : Readings X lift panel e i x ι S s slot wind shift u paid p₀ hδ C₁ C₂ hy) :
    Observations X lift panel e hn hε hβ he i x ι S s slot wind shift
      (fun a => u (labels g e a).1) paid p₀ hδ C₁ C₂ hy a := by
  obtain ⟨G, hG, hbell, hread⟩ := h (mark₀)
  exact observations_of_read X lift panel e hn hε hβ he i x ι S s slot wind shift
    (fun a => u (labels g e a).1) paid p₀ hδ C₁ C₂ hy a G hG hbell hread

end
end SectionConjecture.LogBound.PriceChange.Panel
