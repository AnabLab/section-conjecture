import SectionConjecture.LogBound.PriceChange.InstalledTerms
import SectionConjecture.LogBound.MarkedCatalogue.GridGates

/-!
# Prices of the aligned terms on an installed cast

Proof-PrescribedRows §§4, 8–9 and trchoice 371–425. The installed
source and the raw entry use the same operand trees. Align their
shifts before striking either order. Only the number of windows
and the row count enter the price.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance gridTermsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance gridRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open OperandLetters PriceRows

variable (s : Installation v i r n N X β ξ)
    {Y : Type} [Fintype Y] (P : Prescriptions h d Y)
    (delay : ℕ → ℕ) (hk : 1 < k) (b : ℕ) (y : Y)
    (hd : s.design = (P.five i.1 y).reading i.2)

local notation "terms₀" => Instructions.terms (P.instructions delay) hk

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

local notation "src₀" => Subtype.val (s.source perm hn he)

variable (p : ℕ) (δ : ℝ)
local notation "left₀" => alignTerm p δ (MarkedSource.u src₀)
local notation "right₀" => alignTerm p δ (MarkedSource.v src₀)

include hd in
/-- Align the unstruck terms of the prescription or those of the
actual source. Both choices give the same alphabet and pair. -/
theorem source_grid_pair :
    let t := (terms₀).pair b r i.1 y i.2
    (⟨t.1, alignTerm p δ t.2.1, alignTerm p δ t.2.2⟩ : Σ α : Type, Term α × Term α) =
      ⟨(src₀).α, left₀, right₀⟩ := by
  rw [s.source_pair P delay hk b y hd perm hn he]

include hd in
/-- Each oriented trial has exactly the registered number of rows. -/
theorem source_grid_rows :
    Fintype.card (FullRows.Rows left₀ right₀) = ((terms₀).rows b r i.1 y i.2 : ℕ) ∧
    Fintype.card (FullRows.Rows right₀ left₀) = ((terms₀).rows b r i.1 y i.2 : ℕ) := by
  rw [alignTerm_rows, alignTerm_rows]
  exact s.source_rows P delay hk b y hd perm hn he

/-- The aligned row still uses the unit design's original letters
before the two fill columns are added. -/
theorem source_grid_cols :
    Fintype.card (FullRows.Cols left₀ right₀) = s.design.pair.letters ∧
    Fintype.card (FullRows.Cols right₀ left₀) = s.design.pair.letters := by
  have h := congrArg (fun t : Σ α : Type, Term α × Term α => t.2.1.size + t.2.2.size)
    (s.source perm hn he).property.2.2
  rw [alignTerm_cols, alignTerm_cols, s.design_eq]
  simp only [FullRows.Cols, Fintype.card_sum, Pivot.Branch.card_leaves]
  have hc : (src₀).u.size + (src₀).v.size = (s.p.design s.pick).pair.letters :=
    h.trans ((s.p.design s.pick).pair.row_format.choose_spec _ s.hs false).1
  exact ⟨hc, (Nat.add_comm _ _).trans hc⟩

include hd in
/-- Both aligned orders at the registered row and window counts. -/
theorem source_grid_weight (W : ℕ) :
    let q := ((((terms₀).rows b r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
    q = Output.Family.weight left₀ right₀ W ∧ q = Output.Family.weight right₀ left₀ W := by
  rw [alignTerm_weight, alignTerm_weight]
  exact s.source_weight P delay hk b y hd perm hn he W

include hd in
/-- The `same` and `price` inputs of `WindowPrograms.physicalTest`.
The input price is the first equality of `packetCounts.cell_weight`,
at the raw count of the selected calendar. -/
theorem source_grid_physical {W : ℕ} (hw : W = s.group.P) {q : ℝ}
    (hp : let t := (terms₀).pair b r i.1 y i.2
      q = Output.Family.weight t.2.1 t.2.2 W) :
    let t := (terms₀).pair b r i.1 y i.2
    let f := alignTerm p δ t.2.1
    let g := alignTerm p δ t.2.2
    Output.Family.weight f g W = Output.Family.weight left₀ right₀ s.group.P ∧
      q = Output.Family.weight f g W := by
  dsimp only
  rw [alignTerm_weight, alignTerm_weight]
  refine ⟨?_, hp⟩
  rw [s.source_pair P delay hk b y hd perm hn he, hw]

include hd in
/-- All retained days use the same aligned price in either order
and the full length of the physical source. -/
theorem source_grid_issued (hl : (P.lifts : ℕ) = Fintype.card Γ)
    (hc : P.copies r i.1 y = m i.1 i.2) :
    ∀ᶠ l in U,
      let W := ((s.cal.raw r).window (τ l) : ℕ)
      let q := ((((terms₀).rows (τ l) r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
      ((terms₀).marks r i.1 y : ℕ) * W = N' ∧
        q = Output.Family.weight left₀ right₀ s.group.P ∧
        q = Output.Family.weight right₀ left₀ s.group.P := by
  filter_upwards [s.source_issued P delay hk y hd perm hn he hl hc] with l h
  rw [alignTerm_weight, alignTerm_weight]
  exact h

/-- The margin is constant in the raw day. It scales with the
signal of the replica so that the relative cost is fixed. -/
def gridMargin (k β Ξ : ℝ) (_b r : ℕ) : ℝ :=
  (Ξ - β) * PeriodBounds.signal k r

theorem gridMargin_pos {Ξ : ℝ} (h : β < Ξ) (hk : 1 < k) (b r : ℕ) :
    0 < gridMargin k β Ξ b r :=
  mul_pos (sub_pos.mpr h) (signal_pos hk r)

/-- Rounding at this step attains the target tolerance exactly,
on every day and at every replica. -/
theorem gridMargin_error (β Ξ : ℝ) (hk : 1 < k) (b r : ℕ) :
    β + gridMargin k β Ξ b r / PeriodBounds.signal k r = Ξ := by
  rw [gridMargin, mul_div_cancel_right₀ _ (signal_pos hk r).ne', add_sub_cancel]

/-- The bank needs the same extra room at each raw index. -/
theorem gridMargin_units (β Ξ : ℝ) (hk : 2 ≤ k) (b r : ℕ) :
    gridMargin k β Ξ b r / (units hk b r).R = Ξ - β :=
  mul_div_cancel_right₀ _ (signal_pos (one_lt_two.trans_le hk) r).ne'

/-- Reserve half of the final source tolerance for the grid. -/
theorem gridMargin_half {σ : ℝ} (hσ : 0 < σ) (hk : 2 ≤ k) (b r : ℕ) :
    let δ := gridMargin k (σ / 4) (σ / 2) b r
    0 < δ ∧ σ / 4 + δ / PeriodBounds.signal k r = σ / 2 ∧ δ / (units hk b r).R = σ / 4 := by
  have h := one_lt_two.trans_le hk
  exact ⟨gridMargin_pos (by linarith) h b r, gridMargin_error _ _ h b r,
    (gridMargin_units _ _ hk b r).trans (by ring)⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
