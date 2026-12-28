import SectionConjecture.LogBound.PriceChange.GateWithin
import SectionConjecture.LogBound.PriceChange.TerminalDistance
import SectionConjecture.LogBound.PriceChange.PanelAllowance
import SectionConjecture.LogBound.PriceChange.ScheduledBanks

/-!
# One allowance for both uses of the scheduled scalar path

Trcal 449–495 and trchoice 425–438. Use the very same ordered
list of marked scalar steps in the terminal distance calculation
and in the two operator norm estimates of the reset panel.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.DiagramBounds PriceChange PriceBounds ScalarSteps

namespace PriceChange.TerminalBudget.Schedule

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale) {E : Type} {m : ℕ}

local notation "H₀" n:max => Safe.post (transportModes c orders r n)

private theorem gate_map {E' : Type} (g : E → (H₀ 0 ◇ Y ⇝ H₀ 0 ◇ Y))
    (f : E' → E) (t : Fin (m + 1) → E') :
    gate c orders r Y (g ∘ f) t = gate c orders r Y g (f ∘ t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gate, gate, ih]
    rfl

end PriceChange.TerminalBudget.Schedule

namespace SeedEstimates.ArchSlice.MarkedArray.Installation

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Window HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count)
open scoped Alphabet Classical Grid

local instance scheduledCostSky : InterpolationSystem := recovery.sky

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

variable (s : Installation v i r n N X β ξ)

local notation "H₀" => Safe.post (transportModes a.c s.orders r 0)
local notation "Y₀" j:max => terminalPage s j

open PriceChange.TerminalBudget
open ArchDecay

variable {Y K : Type} [Field K] [NumberField K] {depth : Y → ℕ+} {l : ℕ}

set_option maxHeartbeats 400000 in
/-- The tolerance can be taken from `Schedule.fraction` before the
signal level. Different markings may use different tag types. -/
theorem scheduled_allowance (input : ∀ j, s.ResetDigits j)
    (d₁ : ∀ j, s.Scheduled l j K depth)
    (x : ∀ j, Fin (s.extra + 2) → Stable (Cell a.c.pod.W) (Y₀ j))
    (fee : Fin (s.extra + 1) → ℝ)
    (steps : ∀ j u, let g := (d₁ j).raw ((d₁ j).plan.tags u)
      dist (run g (basePt H₀ ⊠ x j u.succ)) (basePt H₀ ⊠ x j u.castSucc) ≤ fee u ∧
      Within (W := a.c.pod.W) g (fee u))
    {δ : ℝ} (total : ∑ u, fee u ≤ δ * PeriodBounds.signal k r)
    (errors : Flags.rms (fun j => dist (s.A j).z.cell (x j (Fin.last (s.extra + 1))) +
      dist (x j 0) (s.A j).y.cell) ≤ (7 * ξ / 128 - δ) * PeriodBounds.signal k r) :
    Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r ∧
    ∀ j, ∃ u t : ℝ, Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T false) u ∧
      Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T true) t ∧
      u + t ≤ PeriodBounds.signal k r * δ := by
  constructor
  · refine s.endpoint_of_steps (fun j => (d₁ j).raw ∘ (d₁ j).plan.tags) (fun _ => id)
      ?_ x fee (fun j u => (steps j u).1) total errors
    intro j
    rw [Schedule.gate_map]
    exact (d₁ j).gate
  · refine s.reset_within input (fun j => ⟨∑ u, fee u, ?_, total⟩)
    rw [(d₁ j).gate]
    exact Schedule.gate_within a.c s.orders r (Y₀ j) (d₁ j).raw (d₁ j).plan.tags fee
      (fun u => (steps j u).2)

end SeedEstimates.ArchSlice.MarkedArray.Installation
end
end SectionConjecture.LogBound
