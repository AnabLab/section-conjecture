import SectionConjecture.LogBound.PriceChange.GridSamples

/-!
# Signed samples for a panel with its actual terminal actions

Trmark 259–276. Use the same physical units on both orders, with
the full terminal actions already in the panel. In particular the
false terminal can move the moving page as well as the scalar page.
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

local instance panelSampleSky : InterpolationSystem := recovery.sky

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

local notation "src₀" => Panel.marked X lift panel e hn hε hβ he

variable {P₀ : Parameters} {ρ : Type} {M δ y : ℝ} {E : Envelope} {hk : 2 ≤ k}
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ)
    (slot : J ↪ Fin (P₀.ordinary + P₀.privateDim)) (wind : J → ℕ+) (shift : J → Circle)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (hy : |y| ≤ M)
    {U : Ultrafilter ℕ} (τ : ℕ → ℕ)
    (day : ∀ j, ℕ → (g.v j).ι) (tends : ∀ j, Tendsto (day j) U (g.v j).F.W.U)
    (D : Bool → ℕ → Signed.Block n)

local notation "onDay" m:max => (fun j => day j m)
local notation "terms₀" => MarkedSource.roundedTerms src₀
  (marked_sealed_left X lift panel e hn hε hβ he)
  (marked_sealed_right X lift panel e hn hε hβ he)
  (marked_clip X lift panel e hn hε hβ he) p₀ δ

include tends in
set_option maxHeartbeats 400000 in
/-- Both orders use the same physical grid, with its last gates
read by `Panel.marked_windows` at each original slot. -/
theorem terminal_samples
    (reads : ∀ᶠ m in U,
      ∃ (x : PriceRows.Arch P₀ (τ m) ρ) (s : GrowthBudget L depth)
        (u : ∀ a : Fin n, Columns.Charts.Units (panel (labels g e a).1).charts hs
          (day (labels g e a).1 m) J L)
        (paid : (physicalBanks (g := g) (p := fun j => (panel j).f)
          (j := fun j => (panel j).j) (fun j => (panel j).charts) hs e
          (onDay m) ι S s slot wind shift u).Fits hk (τ m) l (M + δ / (units hk (τ m) l).R) E)
        (C₁ C₂ : ℝ),
        (∀ dir a, let rows := gridRows (c := P₀) (paid.price false) p₀ hδ C₁ C₂ hy dir
          (D dir m).source.minus a = (rows.source P₀ false).values x a ∧
          (D dir m).source.plus a = (rows.source P₀ true).values x a) ∧
        ∀ a, Observations X lift panel e hn hε hβ he (onDay m) x ι S s slot wind shift u
          paid p₀ hδ C₁ C₂ hy a) :
    WindowPrice.Samples U (fun a => (programs (terms₀) e a).forward)
      (signal k l * y) (fun m => (D true m).source) ∧
    WindowPrice.Samples U (fun a => (programs (terms₀) e a).backward)
      (signal k l * y) (fun m => (D false m).source) := by
  refine ⟨ArchOutput.Samples.forward (terms₀) e day tends (fun _ _ => rfl)
    (b := D true) ?_ ?_, ArchOutput.Samples.backward (terms₀) e day tends
    (fun _ _ => rfl) (b := D false) ?_ ?_⟩
  all_goals
    intro a
    filter_upwards [reads] with m data
    obtain ⟨x, s, u, paid, C₁, C₂, eqs, obs⟩ := data
  · rw [(eqs true a).1]
    exact (obs a).1.1
  · rw [(eqs true a).2]
    exact (obs a).1.2
  · rw [(eqs false a).1]
    exact (obs a).2.1
  · rw [(eqs false a).2]
    exact (obs a).2.2

end
end SectionConjecture.LogBound.PriceChange.Panel
