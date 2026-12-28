import SectionConjecture.LogBound.PriceChange.ChartOffsets
import SectionConjecture.LogBound.PriceChange.AirySup
import SectionConjecture.LogBound.OperandCosts.TerminalSlopes

/-!
# Paying the moving slope on one axis of the installed chart

Trchoice 34–72 and Proof-Displacement §§2–4. Compare every wire
with the same local bound over the algebraic numbers. A coordinate
missing from the wire, or assigned zero at a place, costs nothing
there. This allows a separate majorant on the time coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates
open scoped Grid Alphabet Classical BigOperators

local instance movingSlopeSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]

open PriceChange OperandCosts
open CompositeHeights (Airy)

private theorem local_sup_le {I Y : Type} [Fintype I] {e : Y → ℕ+}
    (s : I → GrowthBudget K e) (p : Option Nat.Primes) (σ : K →+* completedAt p)
    (y : Y) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, (s i).h p σ y ≤ b) :
    (Finset.univ.sup s).h p σ y ≤ b := by
  generalize (Finset.univ : Finset I) = t
  induction t using Finset.induction_on with
  | empty => exact hb
  | insert i t hi ih =>
    simp only [Finset.sup_insert, GrowthBudget.sup_h, Pi.sup_apply]
    exact sup_le (h i) ih

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- Compare on this variable only, keeping the prescribed zeros at
all embeddings over each specified rational place. -/
theorem wireBudget_h_le (φ : K →+* qbar) (D : ℕ) (j : p.A)
    (A : Airy qbar) (h : ∀ v : Emb qbar, j ∉ p.zeroSlots v.base → p.v.s v ≤ A v)
    (b : Option Nat.Primes) (τ : K →+* completedAt b) :
    (p.wireBudget φ D).h b τ j ≤ A.press φ (Emb.ofCompleted b τ) := by
  change (if j ∈ p.zeroSlots b then 0 else p.v.s.press φ (Emb.ofCompleted b τ)) ≤ _
  split
  · exact (A.press φ).nonneg _
  next hj =>
    apply le_csInf (A.nonempty_fares φ (Emb.ofCompleted b τ))
    rintro _ ⟨v, ⟨hb, ha⟩, rfl⟩
    rw [p.v.s.press_eq φ (v' := v.comap φ) hb.symm ha.symm]
    exact (p.v.s.press_le φ v).trans (h v (by rwa [hb]))

end Wire

namespace Paired

variable [OriginalSpaceLaws] {k η J α t : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {G : ℝ} {M : ℕ} (p : Paired a ι I w η J α t G M)

variable {Y : Type} (q : p.moving.Chart Y)

/-- A pointwise bound for a chart only has to be checked on the
preimages of the requested variable. -/
def OnVariable (y : Y) (A : Airy qbar) : Prop :=
  ∀ j x, q.wire j x = y → ∀ v : Emb qbar, x ∉ (p.moving.r j).zeroSlots v.base →
    (p.moving.r j).v.s v ≤ A v

theorem chartBudget_h_le (φ : K →+* qbar) (n i : ℕ)
    (y : Y) (A : Airy qbar) (h : p.OnVariable q y A)
    (b : Option Nat.Primes) (σ : K →+* completedAt b) :
    (p.chartBudget q φ n i).h b σ y ≤ A.press φ (Emb.ofCompleted b σ) := by
  rw [chartBudget, Moving.Chart.budget, GrowthBudget.dilate_h]
  refine local_sup_le _ _ _ _ ((A.press φ).nonneg _) ?_
  intro j
  rw [Moving.Chart.renamed, GrowthBudget.rename_h]
  by_cases hx : y ∈ Set.range (q.wire j)
  · obtain ⟨x, rfl⟩ := hx
    rw [pad_apply]
    exact (p.moving.r j).wireBudget_h_le φ _ x A (h j x rfl) b σ
  · rw [pad_off _ _ hx]
    exact (A.press φ).nonneg _

end Paired

namespace MarkedArray

local instance pointRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

namespace Installation

variable {v i} {Y : Type} {o : ℕ}

namespace ChartRoute

variable (d₁ : ChartRoute v i Y K o) (n l : ℕ)

/-- No multiplicity from the copies of a marking or from the
wires using this variable. The majorant may depend on the variable. -/
theorem pointBudget_slope (y : Y) (A : Airy qbar)
    (h : ∀ j, (v.pairAt i j).OnVariable (d₁.q j) y A) :
    (d₁.pointBudget n l).slope y ≤ Emb.mean qbar A.val := by
  unfold pointBudget
  refine slope_sup_le_airy _ _ d₁.φ (fun _ => A.press d₁.φ) A ?_ fun _ ξ => A.press_le _ ξ
  intro j b σ
  rw [GrowthBudget.rename_h, show y = (Function.Embedding.refl Y) y from rfl, pad_apply]
  exact (v.pairAt i j).chartBudget_h_le (d₁.q j) d₁.φ n (τ l) y A (h j) b σ

theorem pointBudget_charge (y : Y) (A : Airy qbar)
    (h : ∀ j, (v.pairAt i j).OnVariable (d₁.q j) y A)
    {g X H : ℝ} (cost : AxisCharge g X H (Emb.mean qbar A.val) (d₁.S y)) :
    AxisCharge g X H ((d₁.pointBudget n l).slope y) (d₁.S y) :=
  cost.of_le (d₁.pointBudget_slope n l y A h)

end ChartRoute
end Installation
end MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
