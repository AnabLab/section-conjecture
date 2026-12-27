import SectionConjecture.LogBound.PriceChange.ChartRoute

/-!
# Fixed point and seed offsets of a chart route

Trchoice 34–107 and addendum Proposition 44. Both fares are chosen
before any frequency is sampled. Keep their maxima at each rational
place, including multiplicity from the tensor piles. These two totals
are independent of the coefficient field, route, cast and retained day.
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

local instance offsetSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]

/-- At a place, the offset of the supremum over a finite list
is the largest offset among its members, with zero for an empty list. -/
theorem maximum_b {I Y : Type} {p : Y → ℕ+} (u : I → GrowthBudget K p)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) (t : Finset I) :
    (t.sup u).b v σ = t.fold max 0 (fun j => (u j).b v σ) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [Finset.sup_insert, GrowthBudget.sup_b, Pi.sup_apply, Pi.sup_apply,
      Finset.fold_insert hj, ih]

/-- Sum a placewise offset that is independent of the embedding. -/
theorem offset_of_constant {Y : Type} {p : Y → ℕ+} (u : GrowthBudget K p)
    (f : Option Nat.Primes → ℝ) (h : ∀ v σ, u.b v σ = f v) :
    u.offset = ∑' v, f v := by
  simp only [GrowthBudget.offset, h, Finset.expect_const Finset.univ_nonempty]

namespace Paired

variable [OriginalSpaceLaws] {k η J α t : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {G : ℝ} {M : ℕ} (p : Paired a ι I w η J α t G M)

/-- The most expensive wire at a place suffices for each factor.
The maximum for a preparation with no wires is zero. -/
def pointAt (v : Option Nat.Primes) : ℝ :=
  (factors p.moving.prep.pile : ℝ) *
    Finset.univ.fold max 0 fun j => (p.moving.r j).gateFare.2.envelope.choose v

/-- Every scalar wire uses one common pool fare. -/
def seedAt (v : Option Nat.Primes) : ℝ :=
  (factors p.scalar.prep.pile : ℝ) *
    (p.scalar.P.fare p.scalar.o p.scalar.d).2.envelope.choose v

variable {Y : Type} (q : p.moving.Chart Y) (φ : K →+* qbar) (n i : ℕ)
    (v : Option Nat.Primes) (σ : K →+* completedAt v)

theorem chartBudget_b : (p.chartBudget q φ n i).b v σ = p.pointAt v := by
  rw [chartBudget, Moving.Chart.budget, GrowthBudget.dilate_b, maximum_b]
  rfl

theorem scalarBudget_b : (p.scalarBudget φ n i).b v σ = p.seedAt v := rfl

end Paired

namespace MarkedArray

local instance offsetRecentering : GlobalRecentering := GlobalRecentering.holds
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

/-- The moving constant of this request before selecting a route. -/
def pointOffset : ℝ :=
  ∑' v₀, (Finset.univ : Finset (Fin (count Γ m i))).fold max 0 fun j =>
    (v.pairAt i j).pointAt v₀

/-- The corresponding constant for the Tate preparation. -/
def seedOffset : ℝ :=
  ∑' v₀, (Finset.univ : Finset (Fin (count Γ m i))).fold max 0 fun j =>
    (v.pairAt i j).seedAt v₀

namespace Installation

variable {v i} {Y : Type} {o : ℕ}

namespace ChartRoute

variable (d₁ : ChartRoute v i Y K o) (n l : ℕ)

/-- First part of `chartPrice`, on the actual bank variables. -/
def pointBudget : GrowthBudget K d₁.p :=
  Finset.univ.sup fun j => ((v.pairAt i j).chartBudget (d₁.q j) d₁.φ n (τ l)).rename
    (Function.Embedding.refl _) d₁.p

/-- Second part of `chartPrice`, before merging the terminal charges. -/
def seedBudget : GrowthBudget K d₁.p :=
  Finset.univ.sup fun j => ((v.pairAt i j).scalarBudget d₁.φ n (τ l)).rename (d₁.χ j) d₁.p

theorem pointBudget_offset : (d₁.pointBudget n l).offset = v.pointOffset i := by
  unfold pointOffset
  apply offset_of_constant
  intro v₀ σ
  rw [pointBudget, maximum_b]
  simp only [GrowthBudget.rename_b, Paired.chartBudget_b]

theorem seedBudget_offset : (d₁.seedBudget n l).offset = v.seedOffset i := by
  unfold seedOffset
  apply offset_of_constant
  intro v₀ σ
  rw [seedBudget, maximum_b]
  simp only [GrowthBudget.rename_b, Paired.scalarBudget_b]

end ChartRoute

variable [Nonempty Γ] {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}
    (s : Installation v i r n N X β ξ) (d₁ : ChartRoute v i Y K o)

theorem chartPrice_eq (l : ℕ) (last : GrowthBudget K d₁.p) :
    s.chartPrice d₁ l last =
      (d₁.pointBudget s.b.n l).merge ((d₁.seedBudget s.b.n l).merge last) := rfl

/-- The internal comparison uses exactly the same two budgets. -/
theorem chartPrice_zero (l : ℕ) :
    s.chartPrice d₁ l 0 =
      (d₁.pointBudget s.b.n l).merge (d₁.seedBudget s.b.n l) := by
  rw [s.chartPrice_eq, GrowthBudget.merge_zero]

/-- The same two constants work simultaneously at every retained day.
The coefficient field and the installation may be chosen afterwards. -/
theorem chartOffsets (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test) :
    ∃ C₁ C₂ : ℝ, ∀ {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}
      (s : Installation v i r n N X β ξ) {Y K : Type} [Field K] [NumberField K] {o : ℕ}
      (d₁ : ChartRoute v i Y K o) (l : ℕ) (last : GrowthBudget K d₁.p),
      s.chartPrice d₁ l last =
        (d₁.pointBudget s.b.n l).merge ((d₁.seedBudget s.b.n l).merge last) ∧
      (d₁.pointBudget s.b.n l).offset ≤ C₁ ∧ (d₁.seedBudget s.b.n l).offset ≤ C₂ := by
  refine ⟨v.pointOffset i, v.seedOffset i, ?_⟩
  intro r n N X β ξ s Y K _ _ o d₁ l last
  exact ⟨s.chartPrice_eq d₁ l last, (d₁.pointBudget_offset _ _).le, (d₁.seedBudget_offset _ _).le⟩

end Installation
end MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
