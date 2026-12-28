import SectionConjecture.LogBound.PriceChange.ResetInvoice
import SectionConjecture.LogBound.PriceChange.GridCovered
import SectionConjecture.LogBound.PriceChange.ScheduledAllowance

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

local instance resetCoverSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetCoverRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable {σ : ℝ} (s : Installation v i r n N X (σ / 4) ξ)
    (input : ∀ j, s.ResetDigits j)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "grid₀" => resetGridSource s input perm hn he p hσ

/-- The two post-processing rates and the score ceiling on the installation
give a single cutoff for all forward windows of the reset source. -/
theorem reset_grid_covered {H₁ C₁ K₁ : ℝ}
    (hc : 0 < C₁) (cost : s.design.pair.scoreBound ≤ H₁) (rate : s.p.C ≤ C₁)
    (gates : ∀ j, ∃ a₀ b₀ : ℝ,
      ArchDecay.Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T false) a₀ ∧
      ArchDecay.Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T true) b₀ ∧ a₀ + b₀ ≤ PeriodBounds.signal k r * K₁) :
    ∀ l, ArchDecay.Covered (WireDecay.decay hc (H₁ + σ / 4) K₁) (PeriodBounds.signal k r)
      ((PassiveWindows.programs (grid₀).a perm) l).forward :=
  s.panel_grid_covered perm hn he p hσ (s.resetPanel input) hc cost rate gates

open ShiftedLattice PriceChange PriceBounds ScalarSteps
local notation "H₀" => Safe.post (transportModes a.c s.orders r 0)
local notation "Y₀" j:max => terminalPage s j

open PriceChange.TerminalBudget
open ArchDecay

variable {Y K : Type} [Field K] [NumberField K] {depth : Y → ℕ+} {l : ℕ}

set_option maxHeartbeats 400000 in
/-- The original schedule pays for both the endpoint comparison and
a forward tail fixed at an upper bound for the path allowance. -/
theorem scheduled_covered {H₁ C₁ K₁ : ℝ}
    (hc : 0 < C₁) (cost : s.design.pair.scoreBound ≤ H₁) (rate : s.p.C ≤ C₁)
    (d₁ : ∀ j, s.Scheduled l j K depth)
    (x : ∀ j, Fin (s.extra + 2) → Stable (Cell a.c.pod.W) (Y₀ j))
    (fee : Fin (s.extra + 1) → ℝ)
    (steps : ∀ j u, let g := (d₁ j).raw ((d₁ j).plan.tags u)
      dist (run g (basePt H₀ ⊠ x j u.succ)) (basePt H₀ ⊠ x j u.castSucc) ≤ fee u ∧
      Within (W := a.c.pod.W) g (fee u))
    {δ : ℝ} (total : ∑ u, fee u ≤ δ * PeriodBounds.signal k r)
    (errors : Flags.rms (fun j => dist (s.A j).z.cell (x j (Fin.last (s.extra + 1))) +
      dist (x j 0) (s.A j).y.cell) ≤ (7 * ξ / 128 - δ) * PeriodBounds.signal k r)
    (bound : δ ≤ K₁) :
    ∃ he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r,
      ∀ u, Covered (WireDecay.decay hc (H₁ + σ / 4) K₁) (PeriodBounds.signal k r)
        ((PassiveWindows.programs (resetGridSource s input perm hn he p hσ).a perm) u).forward := by
  obtain ⟨he, lim⟩ := s.scheduled_allowance input d₁ x fee steps total errors
  refine ⟨he, s.reset_grid_covered input perm hn he p hσ hc cost rate ?_⟩
  intro j
  obtain ⟨u, t, hu, ht, h⟩ := lim j
  exact ⟨u, t, hu, ht, h.trans (mul_le_mul_of_nonneg_left bound s.hs.le)⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
