import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.PriceChange.ArithmeticScalar
import SectionConjecture.LogBound.PriceChange.ChartBanks

/-!
# A common arithmetic price for all the windows

Trchoice §23.1 and trwindow 209–221. Fix the programs, charts,
and field embeddings for one array. The scalar cutbacks suffice
for payment on every sample and do not increase the calibrated
price even when the largest costs occur on different markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison Puiseux
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open SeedEstimates SeedEstimates.ArchSlice
open scoped Grid Alphabet Classical

namespace PriceChange

variable {A Y K : Type} [Fintype A] [Field K] [NumberField K]
    {B : A → Type} [∀ j, Fintype (B j)] {ι : ∀ j, B j → Type}
    [∀ j b, Finite (ι j b)] {k J α : ℝ} (η : ℝ) {η' : A → ℝ}
    (p : ∀ j, Moving (ι j) k J α) (t : ∀ j, Program k (η' j) J α)
    (q : ∀ j, (p j).Chart Y) (χ : A → Bool ↪ Y) (φ : K →+* qbar)
    (n b : ℕ) {e : Y → ℕ+} (last : GrowthBudget K e)

/-- Price the two families at one replica and day, keeping the scalar
multipliers explicit. The terminal allowance is shared by all rows. -/
def arithmeticPrice (M : A → ℕ) : GrowthBudget K e :=
  GroupBudget.price
    (fun j => ((p j).chartBudget η (q j) φ n b).rename (Function.Embedding.refl _) e)
    (fun j => ((t j).scalarBudget φ n b (M j)).rename (χ j) e) last

/-- Increasing any scalar multipliers can only increase the common price. -/
theorem arithmeticPrice_mono : Monotone (arithmeticPrice η p t q χ φ n b last) := by
  intro M M' h
  unfold arithmeticPrice GroupBudget.price
  refine GrowthBudget.merge_mono le_rfl (GrowthBudget.merge_mono ?_ le_rfl)
  apply Finset.sup_mono_fun
  intro j _
  have hj := (t j).scalarBudget_mono φ n b (h j)
  exact ⟨(pad_le (χ j) _ _).2 hj.1, hj.2.1, fun v σ => (pad_le (χ j) _ _).2 (hj.2.2 v σ)⟩

/-- Choose the cutback of each program before taking any samples. -/
abbrev cutbackPrice : GrowthBudget K e :=
  arithmeticPrice η p t q χ φ n b last fun j => (t j).P.cutback (t j).d

end PriceChange

namespace SeedEstimates.ArchSlice.MarkedArray.Installation

open Construction JointPlan BoundaryCosts Schanuel.ThermalPrice PriceChange
open Flags.PhaseTests BoundaryCosts.Physical
open FullRows OperandSheets LeafPlacement LeafTemplates

local instance arithmeticPriceSky : InterpolationSystem := recovery.sky
local instance arithmeticPriceRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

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

open Plant.Readings (count)

variable (s : Installation v i r n N X β ξ) {Y K : Type} [Field K] [NumberField K] {o : ℕ}
    (d₁ : ChartRoute v i Y K o) (l : ℕ) (last : GrowthBudget K d₁.p)

local notation "pairs" => MarkedArray.pairAt v i
local notation "moving₀" => (fun j => Paired.moving (pairs j))
local notation "scalar₀" => (fun j => Paired.scalar (pairs j))

/-- Exact agreement at the scalar multipliers used by the calibrations. -/
theorem chartPrice_eq_arithmetic :
    s.chartPrice d₁ l last = arithmeticPrice η moving₀ scalar₀ d₁.q d₁.χ d₁.φ s.b.n (τ l) last
      (fun j => (pairs j).fixed.M) := rfl

/-- The price assigned to the same programs independently of their calibration. -/
abbrev cutbackPrice : GrowthBudget K d₁.p :=
  PriceChange.cutbackPrice η moving₀ scalar₀ d₁.q d₁.χ d₁.φ s.b.n (τ l) last

theorem cutbackPrice_le : s.cutbackPrice d₁ l last ≤ s.chartPrice d₁ l last :=
  arithmeticPrice_mono η moving₀ scalar₀ d₁.q d₁.χ d₁.φ s.b.n (τ l) last
    (fun j => (pairs j).fixed.field.rate)

variable [Fintype Y]

set_option maxHeartbeats 400000 in
/-- The previously assigned price pays all the physical windows,
including both terminal actions, at every marking of this array. -/
theorem chartBlocks_cutback_paid (u : s.Terminal Y K l) (carry : ∀ j, last.Carries (u j))
    (j : Fin (count Γ m i)) (pp : Fin s.group.P) :
    ((s.chartBlocks d₁ l u j).row pp).Paid (s.cutbackPrice d₁ l last) := by
  let p := pairs j
  let q := d₁.q j
  let t := p.scalar
  let g := p.moving.chartUnits η q s.b.n (τ l) (s.hm j)
  let h := t.chartUnits s.b.n (τ l) (s.hm' j)
  refine Columns.Charts.pairedUnits_paid (s.panel j).charts s.hs (s.day l j)
    (Equiv.refl ((s.panel j).j.M (s.day l j))) (I := Y)
    (q.axis true) (q.axis false) (RingHom.id qbar) t.φ (Function.Embedding.refl _)
    (d₁.χ j) d₁.φ g h (u j)
    (s := p.moving.chartBudget η q d₁.φ s.b.n (τ l))
    (s' := t.scalarBudget d₁.φ s.b.n (τ l) (t.P.cutback t.d))
    (d₁.he j) ((d₁.he' j).trans p.scalar_orders)
    (p.moving.chart_stored η q d₁.φ s.b.n (τ l) (d₁.covers j).1 (d₁.cover.inputs j) (s.hm j))
    (t.scalar_stored d₁.φ s.b.n (τ l) p.paths p.cusp p.fixed.field.cover
      (d₁.covers j).2 (s.hm' j)) ?_ ?_ pp
  · exact GroupBudget.merge_le
      (fun j => ((pairs j).moving.chartBudget η (d₁.q j) d₁.φ s.b.n (τ l)).rename
        (Function.Embedding.refl _) d₁.p)
      (fun j => let t := (pairs j).scalar
        (t.scalarBudget d₁.φ s.b.n (τ l) (t.P.cutback t.d)).rename (d₁.χ j) d₁.p) last j
  · exact (carry j).up (GroupBudget.last_le _ _ last)

end SeedEstimates.ArchSlice.MarkedArray.Installation

end
end SectionConjecture.LogBound
