import SectionConjecture.LogBound.PriceChange.EntryCommon
import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.SeedSlopes

/-!
# Paying the slopes of the issued reset banks on one axis

Trchoice 34–104, Proof-Displacement §§2–4 and Proof-SeedSquare §4. As for the chart
routes (`ChartRoute.AxisPaid`), every wire of a moving program is compared on the
requested variable with one local majorant over the algebraic numbers, and the scalar
slope lives only on the common scalar axis. Here the majorants are checked on the
programs and charts of the entries themselves, so the payments are fixed at issue,
before any sample or replica. Together with the offsets from a finite table this gives
the ordinary test on the issued reset banks at offsets fixed at issue.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups Arith
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput MovingGates
open HodgeBounds.CompositeHeights (Airy)
open scoped Alphabet Classical BigOperators

local instance entrySlopesSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds TerminalBudget OperandCosts
open scoped Grid

namespace Program

variable {K : Type} [Field K] [NumberField K] {k η' J α : ℝ} (t : Program k η' J α)
    (φ : K →+* qbar) (n i M : ℕ) {Y : Type} (χ : Bool ↪ Y) (e : Y → ℕ+)

/-- The scalar budget has no slope on the second Tate coordinate, at any multiplier. -/
theorem scalarBudget_slope_true : (t.scalarBudget φ n i M).slope true = 0 := by
  rw [scalarBudget, slope_dilate]
  simp only [GrowthBudget.slope, CuspBudget.wire_zero]
  simp

/-- Off the scalar axis the renamed scalar budget has slope zero. -/
theorem scalarBudget_rename_off {y : Y} (hy : y ≠ χ false) :
    ((t.scalarBudget φ n i M).rename χ e).slope y = 0 := by
  by_cases h : y ∈ Set.range χ
  · obtain ⟨b, rfl⟩ := h
    cases b
    · exact (hy rfl).elim
    · rw [slope_rename, scalarBudget_slope_true]
  · exact slope_rename_off _ _ _ h

/-- On the scalar axis the slope at a place is the press of the pool, at any multiplier. -/
theorem scalarBudget_rename_h (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    ((t.scalarBudget φ n i M).rename χ e).h v σ (χ false) =
      t.P.w.s.press φ (Emb.ofCompleted v σ) := by
  rw [GrowthBudget.rename_h, pad_apply, scalarBudget, GrowthBudget.dilate_h,
    CuspBudget.wire_h_false]
  rfl

end Program

namespace ArchSlice

private theorem local_sup_le {K : Type} [Field K] [NumberField K] {I Y : Type} [Fintype I]
    {e : Y → ℕ+} (s : I → GrowthBudget K e) (p : Option Nat.Primes) (σ : K →+* completedAt p)
    (y : Y) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, (s i).h p σ y ≤ b) :
    (Finset.univ.sup s).h p σ y ≤ b := by
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => exact hb
  | insert i t hi ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_h, Pi.sup_apply]
    exact sup_le (h i) ih

namespace Moving

variable {K : Type} [Field K] [NumberField K] {B : Type} [Fintype B] {ι : B → Type}
    [∀ j, Finite (ι j)] {k J α : ℝ} (p : Moving ι k J α) {Y : Type} (q : p.Chart Y)

/-- A pointwise bound for a chart of a moving program, checked only on the preimages of
the requested variable, as `Paired.OnVariable`. -/
def OnVariable (y : Y) (A : Airy qbar) : Prop :=
  ∀ j x, q.wire j x = y → ∀ v : Emb qbar, x ∉ (p.r j).zeroSlots v.base → (p.r j).v.s v ≤ A v

/-- The slope of the chart budget at a place is at most the press of the majorant, on
every day and replica. -/
theorem chartBudget_h_le (η : ℝ) (φ : K →+* qbar) (n i : ℕ) (y : Y) (A : Airy qbar)
    (h : p.OnVariable q y A) (b : Option Nat.Primes) (σ : K →+* completedAt b) :
    (p.chartBudget η q φ n i).h b σ y ≤ A.press φ (Emb.ofCompleted b σ) := by
  rw [chartBudget, Chart.budget, GrowthBudget.dilate_h]
  refine local_sup_le _ _ _ _ ((A.press φ).nonneg _) ?_
  intro j
  rw [Chart.renamed, GrowthBudget.rename_h]
  by_cases hx : y ∈ Set.range (q.wire j)
  · obtain ⟨x, rfl⟩ := hx
    rw [pad_apply]
    exact (p.r j).wireBudget_h_le φ _ x A (h j x rfl) b σ
  · rw [pad_off _ _ hx]
    exact (A.press φ).nonneg _

end Moving

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {k J α η : ℝ} {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type}
    {r : R → List ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ) {o : ℕ} (slot : Y ↪ Fin o)
    (wind : Y → ℕ+) (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)
    (x : A → ResetEntry k J α η n M i m m' r Y L)

namespace ResetEntry

local notation "point₀" => (pointCharge φ x : GrowthBudget L depth)
local notation "seed₀" => (seedCharge φ x : GrowthBudget L depth)

/-- The point charge pays its slope on a variable with one majorant for all the
entries. -/
theorem pointCharge_slope (y : Y) (A₁ : Airy qbar)
    (h : ∀ j, (x j).data.moving.OnVariable (x j).chart y A₁) :
    (point₀).slope y ≤ Emb.mean qbar A₁.val := by
  unfold pointCharge
  refine slope_sup_le_airy _ _ φ (fun _ => A₁.press φ) A₁ ?_ fun _ ξ => A₁.press_le _ ξ
  intro j b σ
  rw [GrowthBudget.rename_h, show y = (Function.Embedding.refl Y) y from rfl, pad_apply]
  exact (x j).data.moving.chartBudget_h_le (x j).chart η φ n i y A₁ (h j) b σ

/-- The seed charge has no slope off the scalar axes of the entries. -/
theorem seedCharge_slope_zero {y : Y} (hy : ∀ j, y ≠ (x j).axes false) :
    (seed₀).slope y = 0 := by
  refine le_antisymm ?_ ((seed₀).slope_nonneg y)
  rw [seedCharge]
  refine (slope_sup_le_sum _ _).trans ?_
  exact le_of_eq (Finset.sum_eq_zero fun j _ =>
    Program.scalarBudget_rename_off _ φ n i _ (x j).axes depth (hy j))

/-- On a common scalar axis the seed charge pays its slope with one majorant of the
pools of all the entries. -/
theorem seedCharge_slope_of_airy (y : Y) (A₂ : Airy qbar) (hy : ∀ j, (x j).axes false = y)
    (h : ∀ j ξ, (x j).data.scalar.P.w.s ξ ≤ A₂ ξ) :
    (seed₀).slope y ≤ Emb.mean qbar A₂.val := by
  rw [seedCharge]
  refine slope_sup_le_airy _ _ φ (fun j => (x j).data.scalar.P.w.s.press φ) A₂ ?_ ?_
  · intro j v₀ σ
    rw [← hy j, Program.scalarBudget_rename_h]
  · exact fun j ξ => ((x j).data.scalar.P.w.s.press_le φ ξ).trans (h j ξ)

/-- Data on an axis fixed at issue, as `ChartRoute.AxisPaid`: one majorant for the wires
of all the moving programs using it, and on the common scalar axis `y₀` one majorant for
the pools, each paying its mean. -/
structure AxisPaid (y₀ y : Y) (g V W D : ℝ) : Prop where
  point : ∃ A₁ : Airy qbar, (∀ j, (x j).data.moving.OnVariable (x j).chart y A₁) ∧
    AxisCharge g V W (Emb.mean qbar A₁.val) D
  seed : y = y₀ → ∃ A₂ : Airy qbar, (∀ j ξ, (x j).data.scalar.P.w.s ξ ≤ A₂ ξ) ∧
    AxisCharge g V W (Emb.mean qbar A₂.val) D

variable {φ x} {y₀ y : Y} {g V W D : ℝ}

/-- The two charges of the entries on one axis. -/
theorem AxisPaid.charges (h : AxisPaid x y₀ y g V W D) (hy : ∀ j, (x j).axes false = y₀) :
    AxisCharge g V W ((point₀).slope y) D ∧ AxisCharge g V W ((seed₀).slope y) D := by
  obtain ⟨A₁, ha, cost⟩ := h.point
  have hp : AxisCharge g V W ((point₀).slope y) D :=
    cost.of_le (pointCharge_slope φ x y A₁ ha)
  refine ⟨hp, ?_⟩
  by_cases h₀ : y = y₀
  · obtain ⟨A₂, hb, cost'⟩ := h.seed h₀
    exact cost'.of_le (seedCharge_slope_of_airy φ x y A₂ (fun j => (hy j).trans h₀.symm) hb)
  · rw [seedCharge_slope_zero φ x fun j he => h₀ (he.trans (hy j))]
    exact hp.of_le ((point₀).slope_nonneg y)

variable (φ x)
variable {κ : ℝ} {m₀ b₀ j₀ : ℕ} (c : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀)
    {F' H g C₀ C₁ C₂ Cr : ℝ}

set_option maxHeartbeats 400000 in
/-- **The ordinary test on an issued reset bank at offsets fixed at issue.** The two
offsets `C₁`, `C₂` are inputs fixed before any sample (uniform over the days of the key);
the fixed frame of the monomial ramp is added to the seed offset, and every axis is paid by
majorants fixed at issue. -/
theorem banks_paid_common [DecidableEq Y] (hy : ∀ j, (x j).axes false = y₀)
    (hp : (point₀).offset ≤ C₁) (hs : (seed₀).offset ≤ C₂)
    (extra : ℕ) (y₁ y₂ : Y) (j R₀ : ℕ) [NeZero R₀]
    (A₀ : Type) [Fintype A₀] (w₀ regular : GrowthBudget L depth) {s' g₀ : ℝ}
    (hκ : 2 ≤ κ) (hm : (2 : ℝ) ^ m₀ ≤ κ) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (h₁ : R₀ * j = (depth y₁ : ℕ)) (h₂ : R₀ * j = (depth y₂ : ℕ))
    (hw : ∀ v σ, w₀.b v σ =
      ScalarGates.unitCost v R₀ A₀ (2 ^ c.taylor) (depth y₁) (depth y₂) j j)
    (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g) (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (depth y₁ : ℕ)) + 2 * (1 + Real.log (depth y₂ : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H)
    (hframe : frameBound R₀ A₀ ≤ C₀)
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g)
    (pay : ∀ y, AxisPaid x y₀ y g H (κ ^ s') (S y) ∧
      AxisCharge g H (κ ^ s') (w₀.slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (regular.slope y) (S y)) :
    Common (ResetEntry.banks P d fit F q hc K hz φ S
      (sharedFare extra (rampPrice (2 ^ c.taylor) y₁ y₂ j R₀ w₀) regular)
      slot wind shift order x) F' H s' g C₁ (C₂ + C₀) c :=
  banks_ramp_common P d fit F q hc K hz φ S slot wind shift order x c extra y₁ y₂ j R₀ A₀ w₀
    regular hκ hm hcount hp hs h₁ h₂ hw hg₀ hg hH hmesh hframe hreg hprice fun y =>
      ⟨((pay y).1.charges hy).1, ((pay y).1.charges hy).2, (pay y).2.1, (pay y).2.2⟩

set_option maxHeartbeats 400000 in
/-- The same with the offsets of a finite table of programs fixed at issue, when the
programs of every entry occur in the table. -/
theorem banks_table_common [DecidableEq Y] {ι₀ : Type} [Fintype ι₀]
    (T : ι₀ → EntryPrograms k J α) (hy : ∀ j, (x j).axes false = y₀)
    (hx : ∀ j, ∃ t, (x j).data = T t) (extra : ℕ) (y₁ y₂ : Y) (j R₀ : ℕ) [NeZero R₀]
    (A₀ : Type) [Fintype A₀] (w₀ regular : GrowthBudget L depth) {s' g₀ : ℝ}
    (hκ : 2 ≤ κ) (hm : (2 : ℝ) ^ m₀ ≤ κ) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (h₁ : R₀ * j = (depth y₁ : ℕ)) (h₂ : R₀ * j = (depth y₂ : ℕ))
    (hw : ∀ v σ, w₀.b v σ =
      ScalarGates.unitCost v R₀ A₀ (2 ^ c.taylor) (depth y₁) (depth y₂) j j)
    (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g) (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (depth y₁ : ℕ)) + 2 * (1 + Real.log (depth y₂ : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H)
    (hframe : frameBound R₀ A₀ ≤ C₀)
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ)) (hprice : (extra : ℝ) * Cr ≤ g)
    (pay : ∀ y, AxisPaid x y₀ y g H (κ ^ s') (S y) ∧
      AxisCharge g H (κ ^ s') (w₀.slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (regular.slope y) (S y)) :
    Common (ResetEntry.banks P d fit F q hc K hz φ S
      (sharedFare extra (rampPrice (2 ^ c.taylor) y₁ y₂ j R₀ w₀) regular)
      slot wind shift order x) F' H s' g (∑ t, (T t).pointOffset)
      (∑ t, (T t).seedOffset + C₀) c :=
  banks_paid_common P d fit F q hc K hz φ S slot wind shift order x c hy
    (pointCharge_offset_le φ x T hx) (seedCharge_offset_le φ x T hx) extra y₁ y₂ j R₀ A₀ w₀
    regular hκ hm hcount h₁ h₂ hw hg₀ hg hH hmesh hframe hreg hprice pay

end ResetEntry

end ArchSlice
end SeedEstimates
end
end SectionConjecture.LogBound
