import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.PriceChange.UniformPair
import SectionConjecture.LogBound.SeedEstimates.SliceRates

/-!
# Paired designs on all lifts of one marked array

Trmean 37–88. First take the common format bound, then choose
the thermal parameters for the prescribed reference widths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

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

local instance arrayDesignSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance designRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

open Plant.Readings (count count_pos)

local notation "entries" => Plant.Readings.entry Γ m i


/-- A simultaneous bound for the two issued jobs at every replica
of this array. The format is chosen before the calendar. -/
def JobsWithin (D : ℕ) : Prop :=
  ∀ j : Fin (count Γ m i), ∀ n,
    (job (v.pairAt i j).moving.ℓ (v.pairAt i j).move.gates
      (v.pairAt i j).moving.prep (v.pairAt i j).moving.q J (v.pairAt i j).moving.t n).Form k n D ∧
    (job (v.pairAt i j).scalar.ℓ (v.pairAt i j).scalar.gates
      (v.pairAt i j).scalar.prep (v.pairAt i j).scalar.q J (v.pairAt i j).scalar.t n).Form k n D

/-- Use one allowance for the entire finite array of lifts, markings
and requests, including all five tests. -/
theorem array_formats : ∀ᶠ D : ℕ in atTop, ∀ i, v.JobsWithin i D := by
  rw [Filter.eventually_all]
  intro i
  unfold JobsWithin
  rw [Filter.eventually_all]
  intro j
  filter_upwards [(v.pairAt i j).moving_format, (v.pairAt i j).scalar_format] with D hl hr
  exact fun n => ⟨hl n, hr n⟩

/-- Fix the digit charts and gate allowance from a single pair of
menus and three reference forms. Neither the temperature nor the
copy depth depends on which calendar or replica is used. -/
theorem array_design (m₀ m₁ : Menu) (ray left right : ResidueForm) (T₀ : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    ∃ D, (∀ i, v.JobsWithin i D) ∧
    ∃ t ≥ T₀, ∃ (C : ℝ) (q : ℕ) (ζ K : ℝ) (hc : 0 < C) (hz : 0 < ζ)
      (fit : Fits (Sum.elim (pairSites 1 m₀ m₁) (jointWidths ray left right)) t),
      ζ + C / √(2 ^ q) ≤ β ∧ gateAllowance m₀ + gateAllowance m₁ ≤ K ∧
        ∀ hk : 0 < k, rateConstant k (k * t) (D + D) = C ∧
          pairDesign (scaled_pair_fits fit hk) (.leaf ()) q hc K hz =
            pairDesign fit (.leaf ()) q hc K hz := by
  obtain ⟨D, hD⟩ := v.array_formats.exists
  obtain ⟨t, ht, C, q, ζ, K, hc, hz, hf, hβ', hK, h⟩ :=
    uniform_pair m₀ m₁ (jointWidths ray left right) (jointWidths_nonneg ray left right)
      (.leaf ()) T₀ D D hβ
  exact ⟨D, hD, t, ht, C, q, ζ, K, hc, hz, hf, hβ', hK, h k⟩



end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
