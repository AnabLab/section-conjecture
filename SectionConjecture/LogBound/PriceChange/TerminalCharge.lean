import SectionConjecture.LogBound.PriceChange.SlotBanks

/-!
# Charges of the scheduled terminal gates

Proof-OrdinaryRun §§9.2–9.3 and trchoice 65–107. Keep the common
bound on the terminal units tied to their original schedule.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count count_pos)
open scoped Alphabet Classical Grid

local instance terminalChargeSky : InterpolationSystem := recovery.sky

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

open WindowErrors Volume OperandTests
open CostedLists PriceRows MarkedCatalogue FullRows OperandSheets ArchOutput
open ScalarSteps TerminalBudget PadicSchanuel TorusCovariance

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

/-- A terminal ledger tied to these very scheduled steps. For H the
pure time part must be retained as a separate summand. -/
def TerminalCharge [DecidableEq Y] (b : ChartRoute v i Y K (o + n))
    {l : ℕ} (steps : ∀ j, s.Scheduled l j K b.p)
    (last : GrowthBudget K b.p) (R₀ : ℝ) : Prop :=
  let D := Calendar.width s.orders r (τ l)
  ((∃ (x₁ x₂ t₁ : Y) (ramp reg : GrowthBudget K b.p),
      last = sharedFare s.extra ramp reg ∧
      ramp.m ≤ axes b.p x₁ x₂ (1 + 3 * D) ∧
      reg.m ≤ axes b.p x₁ t₁ (1 + 3 * D) ∧
      (∀ j, (steps j).Covered ramp reg) ∧
      60 * (b.S x₁ + b.S x₂) / k ^ 9 +
        s.extra * (60 * (b.S x₁ + b.S t₁) / k ^ 9) ≤ R₀) ∨
   (∃ (x₁ x₂ t₁ : Y) (pre : GrowthBudget K b.p)
      (ramp time : Fin (count Γ m i) → GrowthBudget K b.p)
      (p₁ : Nat.Primes) (σ : K →+* completedAt (some p₁)) (n₁ C : ℝ),
      last = pre.merge (splitLast ramp time) ∧ 0 ≤ n₁ ∧ 0 ≤ C ∧
      pre.m ≤ axes b.p x₁ x₁ (1 + 3 * D) ∧
      (∀ j, (ramp j).m ≤ axes b.p x₁ x₂ (1 + 3 * D)) ∧
      (∀ j, ScalarGates.TimeCost σ t₁ D n₁ C (time j)) ∧
      (∀ j, (steps j).piece.cost ≤ pre.merge ((ramp j).merge (time j))) ∧
      60 * (b.S x₁ + b.S x₁) / k ^ 9 +
        60 * (b.S x₁ + b.S x₂ + n₁ * b.S t₁) / k ^ 9 ≤ R₀))

variable {s}

/-- The two forms of the ledger give the charge and the pointwise
carrying bound on exactly the same marked terminal units. -/
theorem TerminalCharge.payment [DecidableEq Y] {b : ChartRoute v i Y K (o + n)}
    {l : ℕ} {steps : ∀ j, s.Scheduled l j K b.p}
    {last : GrowthBudget K b.p} {R₀ : ℝ}
    (charge : s.TerminalCharge b steps last R₀) (start : s.orders.start ≤ τ l)
    {port : Port Y K .arch} (read : ∀ j, (steps j).Reads port) :
    VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ ∧
      ∀ j, last.Carries (s.scheduledUnits steps j) := by
  have hsignal := (PeriodBounds.signal_pos (one_lt_two.trans_le a.c.large) r).le
  rcases charge with ⟨x, y, t, ramp, reg, rfl, hr, ht, h, lim⟩ |
    ⟨x, y, t, pre, ramp, time, p, σ, n₁, C, rfl, hn, hc, hpre, hr, ht, h, lim⟩
  · obtain ⟨cost, paid⟩ := s.slot_payment b start x y t steps ramp reg hr ht h read
    exact ⟨cost.trans (mul_le_mul_of_nonneg_left lim hsignal), paid⟩
  · obtain ⟨cost, paid⟩ := s.split_payment b start x y t steps pre ramp time hn hc hpre hr ht h read
    exact ⟨cost.trans (mul_le_mul_of_nonneg_left lim hsignal), paid⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
