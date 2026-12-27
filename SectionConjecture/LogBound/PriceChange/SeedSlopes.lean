import SectionConjecture.LogBound.PriceChange.ChartOffsets
import SectionConjecture.LogBound.PriceChange.SlopeSup
import SectionConjecture.LogBound.PriceChange.AirySup
import SectionConjecture.LogBound.OperandCosts.TerminalSlopes

/-!
# Slopes of the scalar preparation on a chart route

Trchoice 89–104 and Proof-SeedSquare §4. The Tate gate uses only
the cusp root. The scalar slope vanishes on all other coordinates
even when some of the auxiliary arguments share a slot. A common
pool charges its mean only once across all markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange OperandCosts
open HodgeBounds.CompositeHeights (Airy)
open scoped Grid Alphabet Classical BigOperators

local instance seedSlopeSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]

namespace CuspBudget

variable (φ : K →+* qbar) (p : Pool) (o : Extras) (d M D : ℕ)

theorem wire_h_false (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    (wire φ p o d M D).h v σ false = (wage φ p o d).a v σ := by
  simp [wire, paidZero, zeroOn]

theorem wire_slope : (wire φ p o d M D).slope false = (wage φ p o d).total := by
  simp only [GrowthBudget.slope, wire_h_false, CompositeHeights.Wage.total]

theorem wire_slope_le :
    (wire φ p o d M D).slope false ≤ Emb.mean qbar p.w.s.val :=
  (wire_slope φ p o d M D).trans_le (wage_total φ p o d)

end CuspBudget

namespace ArchSlice
namespace Paired

variable [OriginalSpaceLaws] {k η J α t : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {G : ℝ} {M : ℕ} (p : Paired a ι I w η J α t G M)


variable (φ : K →+* qbar) (n i : ℕ)

theorem scalarBudget_slope :
    (p.scalarBudget φ n i).slope false =
      (CuspBudget.wage φ p.scalar.P p.scalar.o p.scalar.d).total := by
  rw [scalarBudget, slope_dilate, CuspBudget.wire_slope]

theorem scalarBudget_slope_zero : (p.scalarBudget φ n i).slope true = 0 := by
  rw [scalarBudget, slope_dilate]
  simp only [GrowthBudget.slope, CuspBudget.wire_zero]
  simp

variable {Y : Type} (χ : Bool ↪ Y) (e : Y → ℕ+)

theorem scalarBudget_rename_off {y : Y} (hy : y ≠ χ false) :
    ((p.scalarBudget φ n i).rename χ e).slope y = 0 := by
  by_cases h : y ∈ Set.range χ
  · obtain ⟨b, rfl⟩ := h
    cases b
    · exact (hy rfl).elim
    · rw [slope_rename, scalarBudget_slope_zero]
  · exact slope_rename_off _ _ _ h

theorem scalarBudget_rename_h (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    ((p.scalarBudget φ n i).rename χ e).h v σ (χ false) =
      p.scalar.P.w.s.press φ (Emb.ofCompleted v σ) := by
  rw [GrowthBudget.rename_h, pad_apply, scalarBudget, GrowthBudget.dilate_h,
    CuspBudget.wire_h_false]
  rfl

end Paired

namespace MarkedArray.Installation.ChartRoute

local instance seedSlopeRecentering : GlobalRecentering := GlobalRecentering.holds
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
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {Y : Type} {o : ℕ}
    (d₁ : ChartRoute v i Y K o) (n l : ℕ)

/-- There is no contribution from the auxiliary argument, from
time, or from any axis outside the common scalar cusp. -/
theorem seedBudget_slope_zero {y : Y} (hy : y ≠ d₁.y) :
    (d₁.seedBudget n l).slope y = 0 := by
  refine le_antisymm ?_ ((d₁.seedBudget n l).slope_nonneg y)
  rw [seedBudget]
  refine (slope_sup_le_sum _ _).trans ?_
  exact le_of_eq (Finset.sum_eq_zero fun j _ =>
    (v.pairAt i j).scalarBudget_rename_off d₁.φ n (τ l) (d₁.χ j) d₁.p
      (fun he => hy (he.trans (d₁.hy j))))

/-- For separately priced scalar families, the sum of the individual
mean prices suffices. Dilation does not change the slope. -/
theorem seedBudget_slope_sum :
    (d₁.seedBudget n l).slope d₁.y ≤
      ∑ j, Emb.mean qbar (v.pairAt i j).scalar.P.w.s.val := by
  rw [seedBudget]
  refine (slope_sup_le_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← d₁.hy j, slope_rename, Paired.scalarBudget_slope]
  exact CuspBudget.wage_total _ _ _ _

/-- A pointwise bound for the scalar pools gives a single mean,
independent of the number of lifts, choices and labels. -/
theorem seedBudget_slope_of_airy (A : Airy qbar)
    (h : ∀ j ξ, (v.pairAt i j).scalar.P.w.s ξ ≤ A ξ) :
    (d₁.seedBudget n l).slope d₁.y ≤ Emb.mean qbar A.val := by
  rw [seedBudget]
  refine slope_sup_le_airy _ _ d₁.φ
    (fun j => (v.pairAt i j).scalar.P.w.s.press d₁.φ) A ?_ ?_
  · intro j v₀ σ
    rw [← d₁.hy j, Paired.scalarBudget_rename_h]
  · exact fun j ξ => ((v.pairAt i j).scalar.P.w.s.press_le d₁.φ ξ).trans (h j ξ)

/-- In particular the common Tate pool can be paid once. -/
theorem seedBudget_slope_of_pool (P : Pool) (h : ∀ j, (v.pairAt i j).scalar.P = P) :
    (d₁.seedBudget n l).slope d₁.y ≤ Emb.mean qbar P.w.s.val :=
  d₁.seedBudget_slope_of_airy n l P.w.s fun j ξ => by rw [h j]

variable {g X T₀ S : ℝ}

/-- Supply an independent price at each coordinate. In particular a
time slot distinct from the scalar cusp needs only the zero-slope test. -/
theorem seedBudget_axis_of_airy (y : Y) (A : Airy qbar)
    (h : ∀ j ξ, (v.pairAt i j).scalar.P.w.s ξ ≤ A ξ)
    (cusp : y = d₁.y → AxisCharge g X T₀ (Emb.mean qbar A.val) S)
    (away : y ≠ d₁.y → AxisCharge g X T₀ 0 S) :
    AxisCharge g X T₀ ((d₁.seedBudget n l).slope y) S := by
  by_cases hy : y = d₁.y
  · subst y
    exact (cusp rfl).of_le (d₁.seedBudget_slope_of_airy n l A h)
  · rw [d₁.seedBudget_slope_zero n l hy]
    exact away hy

/-- With the common scalar pool of the issued list, the original
`Pool.Charged` bound pays the cusp at any larger height. -/
theorem seedBudget_axis_of_charged (P : Pool) (h : ∀ j, (v.pairAt i j).scalar.P = P)
    {N d : ℕ} {H : ℝ} (hp : P.Charged d H N) (hg : (N : ℝ) + 1 ≤ g)
    (hX : H ≤ X) (ht : 0 < T₀) (hd : T₀ ≤ g * S) :
    AxisCharge g X T₀ ((d₁.seedBudget n l).slope d₁.y) S := by
  refine AxisCharge.of_axis ⟨ht, ?_, hd⟩
  have hH := zero_le_one.trans hp.budget
  calc
    _ ≤ N * H + H := add_le_add ((d₁.seedBudget_slope_of_pool n l P h).trans hp.low) hp.budget
    _ = ((N : ℝ) + 1) * H := by rw [add_mul, one_mul]
    _ ≤ g * X := mul_le_mul hg hX hH ((by positivity : 0 ≤ (N : ℝ) + 1).trans hg)

end MarkedArray.Installation.ChartRoute
end ArchSlice

end
end SectionConjecture.LogBound.SeedEstimates
