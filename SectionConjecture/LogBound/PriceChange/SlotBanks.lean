import SectionConjecture.LogBound.PriceChange.ScheduledFare

/-!
# Scheduled banks with initial slot motions

Proof-OrdinaryRun §§9.2–9.3 and trchoice 61–88. The ordinary ramp
has poles at the deep and ramp slots. In the prefix the initial
motions can have poles at deep and time. Keep these two allowances
separate when paying the bank.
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

local instance slotFareSky : InterpolationSystem := recovery.sky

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

variable {N' : ℕ} (perm : Fin N' ≃ Fin N)

private theorem slot_cap [DecidableEq Y] (b : ChartRoute v i Y K (o + n))
    {l : ℕ} (hl : s.orders.start ≤ τ l) (x y : Y) (u : GrowthBudget K b.p)
    (h : u.m ≤ axes b.p x y (1 + 3 * Calendar.width s.orders r (τ l))) :
    VolumeComparison.tick (τ l) * (5 * u.pit b.S) ≤
      PeriodBounds.signal k r * (60 * (b.S x + b.S y) / k ^ 9) := by
  have hs : 0 ≤ b.S := fun y => (b.depth y).le
  have hp := (ramp_common (u := fun _ : Unit => (1 : Air Y K Unit))
    (Calendar.width s.orders r (τ l)) x y (fun _ => u)
    (fun _ => h) (fun _ => u.carries_one)).2 b.S hs
  rw [Finset.sup_const Finset.univ_nonempty] at hp
  exact ramp_cap x y s.orders a.c.large hl hs hp

set_option maxHeartbeats 400000 in
/-- A common event for schedules with one ordinary ramp and a
prefix price supported on the two slot motions. The regular
majorant can include both slot prices even at a marking using
only one of them. -/
theorem slot_banks [DecidableEq Y] (b : ChartRoute v i Y K (o + n))
    {E : Envelope} {M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (x y t : Y) (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ +
      (60 * (b.S x + b.S y) / k ^ 9 + s.extra * (60 * (b.S x + b.S t) / k ^ 9)) ≤ E.F)
    {σ : qbar →+* ℂ} {z : UnitAddTorus (Fin o)} (slots : s.AtChartSlots b σ z) :
    ∀ᶠ l in U, s.ChartReadsAt b l ∧
      ∀ (d₀ : ∀ j, s.Scheduled l j K b.p) (ramp regular : GrowthBudget K b.p),
        ramp.m ≤ axes b.p x y (1 + 3 * Calendar.width s.orders r (τ l)) →
        regular.m ≤ axes b.p x t (1 + 3 * Calendar.width s.orders r (τ l)) →
        (∀ j, (d₀ j).Covered ramp regular) →
        (∀ j, (d₀ j).Reads (b.port z s.z σ)) →
        (s.chartBanks b l (s.scheduledUnits d₀) perm (sharedFare s.extra ramp regular)).Fits
          a.c.large (τ l) r (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  have days : ∀ᶠ l in U, s.orders.start ≤ τ l := by
    have hs : ∀ᶠ d in a.c.pod.b.U, s.orders.start ≤ d :=
      a.c.free (eventually_ge_atTop _)
    rw [a.filter] at hs
    exact ThermalSamples.days.mp hs
  filter_upwards [days, s.paid_readings b perm (M₀ := M₀) (δ := δ) hn hl ht hm hD
    allow slots.fixed] with l h₀ h
  refine ⟨h.1, fun d₀ ramp regular hr ht hc hp => h.2 (s.scheduledUnits d₀)
    (sharedFare s.extra ramp regular) ?_ (fun j => (d₀ j).carries (hc j) (hp j))⟩
  have ha := slot_cap s b h₀ x y ramp hr
  have hb := mul_le_mul_of_nonneg_left (slot_cap s b h₀ x t regular ht)
    (Nat.cast_nonneg s.extra : (0 : ℝ) ≤ _)
  rw [sharedFare, GrowthBudget.pit_merge, GrowthBudget.pit_dilate]
  linarith only [ha, hb]

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
