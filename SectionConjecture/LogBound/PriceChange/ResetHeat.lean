import SectionConjecture.LogBound.PriceChange.TerminalHeat
import SectionConjecture.LogBound.PriceChange.ResetInvoice

/-!
# Heating the two reset programs at each sampled strike

Use the actual jobs before the positions in a panel are repeated. The
bound applies on the full list with its original labels and window order.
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

local instance heatResetSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance heatResetRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (input : ∀ j, s.ResetDigits j) {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "δ₀" => gridMargin k (σ / 4) (σ / 2) 0 r


local notation "grid₀" => resetGridSource s input perm hn he p hσ
local notation "list₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm

set_option maxHeartbeats 400000 in
/-- The local temperature and dimension bounds in `samples_window`.
These bounds are used to obtain limits at the two signed observations. -/
theorem reset_heat (strike : ℝ) :
    ∃ D N A : ℝ, 8 * D + 2 ≤ N ∧ ((grid₀).u.size + (grid₀).v.size : ℝ) + 2 ≤ N ∧
      0 ≤ A ∧ ∀ f, (list₀ f).forward.HeatedAt a.c.large r D N A (PeriodBounds.signal k r * strike) ∧
        (list₀ f).backward.HeatedAt a.c.large r D N A (PeriodBounds.signal k r * strike) := by
  obtain ⟨N₀, one, letters, fee, rank, size⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and
      ((eventually_ge_atTop ((s.design.pair.letters : ℝ) + 2)).and
        ((eventually_ge_atTop s.p.T).and
          ((eventually_ge_atTop (8 * s.dimension + 2)).and
            (eventually_ge_atTop (((grid₀).u.size + (grid₀).v.size : ℝ) + 2)))))).exists
  let : ∀ i, NeZero (Calendar.width s.orders r i) :=
    fun _ => ⟨(Calendar.positive s.orders).ne'⟩
  have tune := Calendar.tuned (w := a.c.pod.W.thermalScale) s.orders a.c.large one_pos r id
    (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick))
  have rate := mode_hasRate tune
    (.of_forall (congrFun (a.c.tick.trans (a.c.step.symm.trans s.d₀.step))))
  have hw := rate.warm (Calendar.dyadic s.orders r id)
  have hM := modes_ok a.c _ (mode_ok a.c tune) hw rate s.extra
  have all := terminal_heat v s.ha s.inner i s.cal s.hb s.φ s.D s.order
    (X := X) (endpoint := s.endpoint) (z := s.z) (scaled_pair_fits s.p.fit s.positive)
    s.p.q s.p.hc s.p.K s.p.hz s.d₀ s.hs s.pick (s.resetPanel input)
    (fun j => (s.jobs j s.b.n).1) (fun j => (s.jobs j s.b.n).2) (fun _ => hM.2.2)
    perm hn s.hξ s.p.close he p δ₀ one letters (mul_le_mul_of_nonneg_left fee s.positive.le) |strike|
  obtain ⟨A, hA, heat⟩ := ((eventually_ge_atTop (0 : ℝ)).and all).exists
  exact ⟨s.dimension, N₀, A, rank, size, hA, fun f => heat f strike le_rfl⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
