import SectionConjecture.LogBound.PriceChange.RcvStore
import SectionConjecture.LogBound.OperandSheets.PreparedWindow
import SectionConjecture.LogBound.TraceCharts.GridObservation
import SectionConjecture.LogBound.SeedEstimates.ChartRadius

/-!
# The complete H row with a single template for all markings

Trmean 190–250. Use one template per window and address, built from
any reference occurrence. Change only the moving series at each position.
The last actions are free, so the same identity handles a reset of
the lead bank and the omission of the last actions in the common bank.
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

local instance receiverDataSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

open InternalSheets

private theorem window_prepared {T : Design} {X : Type} [Fintype X] {B : Scored.Bank X}
    (W : OperandSheets.Window T B Y L) (price : ℝ) (dir : Bool)
    (js jc : Y) (x : T.I → PointLeaf 1 1 Y B.Leg)
    (y : Address T.I T.q → PointLeaf 1 1 Y B.Leg)
    (hy : ∀ c, y c = (x c.1).prepare (W.placement.prep (.inl c.1) c.2))
    (h : ∀ l, W.placement.motion l = (x l).point js jc 1 1 φ IsPrimitiveRoot.one)
    (hs : ∀ l, Stored φ last ((x l).gate js jc 1 1 φ IsPrimitiveRoot.one)) :
    (W.sheet price dir).data =
      (SheetRow.ofLeaves (B := B) js jc 1 1 φ IsPrimitiveRoot.one
        (T.pair.term price dir) (T.pair.term price (!dir))
        y W.placement.ref
        (W.last dir) (W.last (!dir)) W.present W.future ⟨B.anchor, B.anchor.property⟩
        (T.pair.radius price dir) (T.pair.radius price (!dir))).data := by
  rw [funext hy]
  have he := funext (W.sheet_point_eq_prepare x price dir h hs)
  unfold SheetRow.ofLeaves
  rw [← he]
  rfl

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable (ξ : Bool ↪ Y)

open Arith

local notation "charge₀" => cutbackPrice η (fun j => HRead.moving (p j))
    (fun j => HRead.scalar s (p j)) b (fun _ => ξ) φ n i last

omit [Fintype Y] in
/-- The same strict inequality at the charged point prices the analytic
ray and each of its individual shots, at the original wire coordinates. -/
theorem hChart_strict (a : A) {place : Option Nat.Primes}
    (τ : qbar →+* completedAt place) {r₀ : Y → ℝ}
    (h : ∀ y, (charge₀).h place (τ.comp φ) y < r₀ y) :
    (∀ y, ((p a).moving.chartBudget η (b a) φ n i).h place (τ.comp φ) y < r₀ y) ∧
    ∀ j x, (((p a).moving.r j).wireBudget φ (TensorBand.tone k η n i)).h
      place (τ.comp φ) x < r₀ ((b a).wire j x) := by
  have ha := GroupBudget.merge_le (fun j =>
      ((p j).moving.chartBudget η (b j) φ n i).rename (Function.Embedding.refl _) depth)
    (fun _ : A => (s.scalarBudget φ n i (s.P.cutback s.d)).rename ξ depth) last a
  have bound (y : Y) : ((p a).moving.chartBudget η (b a) φ n i).h place (τ.comp φ) y <
      r₀ y := by
    have hy := ((GrowthBudget.left_le_merge _ _).trans ha).2.2 place (τ.comp φ)
      ((Function.Embedding.refl Y) y)
    rw [GrowthBudget.rename_h, pad_apply] at hy
    exact hy.trans_lt (h y)
  exact ⟨bound, fun j x =>
    ((b a).wire_le φ η n i j place (τ.comp φ) x).trans_lt (bound _)⟩

local notation "U₀" => arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i b (fun _ => ξ) φ u S last slot wind shift order
local notation "entry₀" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b (fun _ => ξ)

/-- The prepared template does not use the occurrence when changing
the series. The scalar variables have a fixed inclusion on this bank. -/
def rowTemplate (a : A) (w : Fin P) (c : Address (design₀).I (design₀).q) :=
  ((entry₀) a c.1).prepare ((bank₀).prep w (.inl c.1) c.2)

/-- Replace the moving series at its original type. The record update
is checked once, for an arbitrary unprepared leaf and permutation. -/
def refillMoving {Q : Type} (x : PointLeaf 1 1 Y Q) (π : Equiv.Perm Q)
    (m : Air x.I qbar x.XM) : PointLeaf 1 1 Y Q :=
  { x.prepare π with gM := m, gS := x.gS }

omit [Fintype Y] in
private theorem refillMoving_eq {Q : Type} (x : PointLeaf 1 1 Y Q) (π : Equiv.Perm Q)
    (m : Air x.I qbar x.XM) (y : PointLeaf 1 1 Y Q)
    (h : x.inVariables x.ψM x.ψS m x.gS = y) :
    refillMoving x π m = y.prepare π := by
  subst y
  rfl

/-- An occurrence read in the prepared reference template. This is
definitionally the leaf in `GraphData.assigned_at_end`, with the two
components read from the sampled and reference entries respectively. -/
def rowAt (a₀ j : A) (w : Fin P) (c : Address (design₀).I (design₀).q) :=
  refillMoving ((entry₀) a₀ c.1) ((bank₀).prep w (.inl c.1) c.2) ((entry₀) j c.1).gM

local notation "at₀" => rowAt v η s n M P d hm hm' fit F q hc K hz D hw i p b ξ

omit [Fintype A] in
private theorem template_at (a₀ j : A) (w : Fin P) (c : Address (design₀).I (design₀).q) :
    (at₀) a₀ j w c = ((entry₀) j c.1).prepare ((bank₀).prep w (.inl c.1) c.2) :=
  refillMoving_eq ((entry₀) a₀ c.1) ((bank₀).prep w (.inl c.1) c.2) ((entry₀) j c.1).gM
    ((entry₀) j c.1) (hLetter_inVariables v η s n M P d hm hm' fit F q hc K hz D hw i p b
      (fun _ => ξ) p b (fun _ => ξ) a₀ j c.1)

omit [Fintype A] in
/-- The prepared gate uses the same price at every address, including
when the reference occurrence differs from the sampled occurrence. -/
theorem template_stored (a₀ j : A) (w : Fin P)
    (hs : ∀ l, Stored φ last (((entry₀) j l).gate ((b j).axis true) ((b j).axis false)
      1 1 φ IsPrimitiveRoot.one)) (c : Address (design₀).I (design₀).q) :
    Stored φ last (((at₀) a₀ j w c).gate
      ((b j).axis true) ((b j).axis false) 1 1 φ IsPrimitiveRoot.one) := by
  rw [template_at]
  exact PointLeaf.stored_prepare _ (hs c.1)

set_option maxHeartbeats 400000 in
/-- The exact row equality used by the endpoint assignment, in either
order. The sampled template need not have been taken at this lift. -/
theorem arithmeticBanks_prepared (a₀ : A) (a : Fin N) (price : ℝ) (dir : Bool)
    (terminal : Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (hs : ∀ l, Stored φ (charge₀) (((entry₀) (order a).1 l).gate
      ((b (order a).1).axis true) ((b (order a).1).axis false) 1 1 φ IsPrimitiveRoot.one)) :
    letI W := { (U₀).row a with last := terminal }
    let j := (order a).1
    let w := (order a).2
    (W.sheet price dir).data =
      (SheetRow.ofLeaves (B := (bank₀).bank) ((b j).axis true) ((b j).axis false)
        1 1 φ IsPrimitiveRoot.one ((design₀).pair.term price dir) ((design₀).pair.term price (!dir))
        ((at₀) a₀ j w)
        (fun c => (bank₀).prep w (.inr c.1) c.2)
        (terminal dir) (terminal (!dir)) ((bank₀).present w) ((bank₀).future w)
        ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩
        ((design₀).pair.radius price dir) ((design₀).pair.radius price (!dir))).data := by
  intro j w
  let W₀ : OperandSheets.Window (design₀) (bank₀).bank Y L :=
    ⟨⟨hMotion v η s n M P d hm hm' fit F q hc K hz D hw i p b (fun _ => ξ) φ j,
      (bank₀).prep w⟩, terminal, (bank₀).present w, (bank₀).future w, (bank₀).disjoint w⟩
  exact window_prepared φ (charge₀) (B := (bank₀).bank)
    W₀ price dir ((b j).axis true) ((b j).axis false)
    ((entry₀) j)
    ((at₀) a₀ j w)
    (template_at v η s n M P d hm hm' fit F q hc K hz D hw i p b ξ a₀ j w)
    (fun l => (hLetter_point v η s n M P d hm hm' fit F q hc K hz D hw i p b
      (fun _ => ξ) φ j l).symm) hs

set_option maxHeartbeats 400000 in
/-- Compile the prepared row with both scores and both fill radii aligned.
The two last gates follow their operands in either direction. -/
theorem arithmeticBanks_prepared_grid (p₀ : ℕ) (δ : ℝ) (a₀ : A) (a : Fin N) (price : ℝ) (dir : Bool)
    (terminal : Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (hs : ∀ l, Stored φ (charge₀) (((entry₀) (order a).1 l).gate
      ((b (order a).1).axis true) ((b (order a).1).axis false) 1 1 φ IsPrimitiveRoot.one)) :
    letI W := { (U₀).row a with last := terminal }
    let j := (order a).1
    let w := (order a).2
    (W.gridSheet p₀ δ price dir).data =
      (SheetRow.ofLeaves (B := (bank₀).bank) ((b j).axis true) ((b j).axis false)
        1 1 φ IsPrimitiveRoot.one (alignTerm p₀ δ ((design₀).pair.term price (!dir)))
        (alignTerm p₀ δ ((design₀).pair.term price dir))
        ((at₀) a₀ j w)
        (fun c => (bank₀).prep w (.inr c.1) c.2)
        (terminal (!dir)) (terminal dir) ((bank₀).present w) ((bank₀).future w)
        ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩
        (align p₀ δ ((design₀).pair.radius price (!dir)))
        (align p₀ δ ((design₀).pair.radius price dir))).data := by
  have h := arithmeticBanks_prepared v η s n M P d hm hm' fit F q hc K hz D hw i
    p b φ u S last slot wind shift order ξ a₀ a price (!dir) terminal hs
  cases dir <;> exact congrArg (fun x : RowData Y L => x.rounded p₀ δ) h

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
