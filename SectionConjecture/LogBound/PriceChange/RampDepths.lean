import SectionConjecture.LogBound.PriceChange.ChartCharges
import SectionConjecture.LogBound.PriceChange.InsideCommon

/-!
# Depth estimates for the three placed banks

Trchoice 34–107, 165–206. Separate the two common-field slope
bounds from the two terminal ones. On H, use the full moving
allowance off the time axis and the smaller allowance on it.
The internal bank has neither terminal and retains both offsets.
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

local instance depthSky : InterpolationSystem := recovery.sky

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

open OperandCosts

variable (b : ChartRoute v i Y K o) (l : ℕ) (u : s.Terminal Y K l)
    {N' : ℕ} (perm : Fin N' ≃ Fin N)
    {m₀ : ℕ} (c : Cutoffs k (Flags.Amplitude.dyadic m₀) (τ l) r)
    {F H g C₀ C : ℝ}


open Scales

/-- The four charges prior to fixing the order of the two terms. -/
def ChartRoute.PaidAt (w₀ regular : GrowthBudget K b.p) (z : Y) (g X₁ X₂ : ℝ) : Prop :=
  b.AxisPaid z g X₁ X₂ (b.S z) ∧
  AxisCharge g X₁ X₂ (w₀.slope z) (b.S z) ∧
  AxisCharge g X₁ X₂ (regular.slope z) (b.S z)

variable [DecidableEq Y] (x y : Y) (j R : ℕ) [NeZero R] (A : Type) [Fintype A]
    (w₀ regular : GrowthBudget K b.p) (hcount : (Fintype.card Y : ℝ) ≤ F)
    (hm : (2 : ℝ) ^ m₀ ≤ k) (hx : R * j = (b.p x : ℕ)) (hy : R * j = (b.p y : ℕ))
    (hw : ∀ v σ, w₀.b v σ = ScalarGates.unitCost v R A (2 ^ c.taylor) (b.p x) (b.p y) j j)
    {g₀ : ℝ} (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g)
    (hframe : frameBound R A ≤ C₀)
    (hreg : regular.offset ≤ C * ((1 + 2 ^ c.taylor) * k)) (hprice : (s.extra : ℝ) * C ≤ g)
    {t : ℝ}

local notation "fare₀" => sharedFare s.extra (rampPrice (2 ^ c.taylor) x y j R w₀) regular
local notation "mesh₀" => 2 * (1 + Real.log (b.p x : ℕ)) + 2 * (1 + Real.log (b.p y : ℕ)) +
  Real.log 2 + 7

include hcount hm hx hy hw hg₀ hg hframe hreg hprice

set_option maxHeartbeats 400000 in
/-- All non-H tests use the same two charges at every axis. -/
theorem ramp_common (hH : 1 ≤ H) (hmesh : mesh₀ ≤ g₀ * H)
    (pay : ∀ z, b.PaidAt w₀ regular z g H (k ^ t)) :
    Common (s.chartBanks b l u perm (fare₀)) F H t g
      (v.pointOffset i) (v.seedOffset i + C₀) c := by
  obtain ⟨ch, rates⟩ := s.ramp_charges b l u perm c x y j R A w₀ regular hcount
    hm hx hy hw hg₀ hg hH hmesh hframe hreg hprice
  refine ch.common a.c.large (by linarith only [hg₀, hg]) (zero_lt_one.trans_le hH) ?_
  intro z
  obtain ⟨hp, hw, hr⟩ := pay z
  obtain ⟨hm, hs⟩ := hp.charges s.b.n l
  exact rates z _ _ hm hs hw hr

set_option maxHeartbeats 400000 in
/-- H uses a single time coordinate. The two estimates have identical
offsets so the row can be registered with the same price data. -/
theorem ramp_arc (band : Band) (ht : ℝ) (clock : Y) (S : Y → ℝ)
    (hmesh : mesh₀ ≤ g₀ * ordinary band k) (hc : 0 ≤ C₀) (hH : 0 < H)
    (other : ∀ z, z ≠ clock → b.PaidAt w₀ regular z g
      (ordinary band k + ramp band k) (k ^ t))
    (time : b.PaidAt w₀ regular clock g 1 (k ^ ht))
    (internal : ∀ z, b.AxisPaid z g H (k ^ t) (S z)) :
    Lead (s.chartBanks b l u perm (fare₀)) F band ht t g
      (v.pointOffset i) (v.seedOffset i + C₀) c ∧
    Common (s.inside b l u perm (fare₀) S).banks F H t g
      (v.pointOffset i) (v.seedOffset i + C₀) c := by
  have h₁ := ordinary_one band (one_le_two.trans a.c.large)
  obtain ⟨ch, rates⟩ := s.ramp_charges b l u perm c x y j R A w₀ regular hcount
    hm hx hy hw hg₀ hg h₁ hmesh hframe hreg hprice
  have pos : 0 < g := by linarith only [hg₀, hg]
  refine ⟨ch.lead a.c.large pos {clock} ?_ ?_, s.inside_common b l u perm (fare₀) S c
    hcount pos hH hc internal⟩
  · intro z hz
    obtain ⟨hp, hw, hr⟩ := other z hz
    obtain ⟨hm, hs⟩ := hp.charges s.b.n l
    exact rates z _ _ hm hs hw hr
  · intro z hz
    change z = clock at hz
    subst z
    obtain ⟨hp, hw, hr⟩ := time
    obtain ⟨hm, hs⟩ := hp.charges s.b.n l
    exact rates clock _ _ hm hs hw hr

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
