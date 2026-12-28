import SectionConjecture.LogBound.PriceChange.RampDepths
import SectionConjecture.LogBound.PriceChange.ResetBlocks

/-!
# Four slope payments for the reset banks

Trchoice 65–107 and addendum Proposition 44. The reset banks have the same common price
`chartPrice` as the chart banks, so the split of `shared_charges` applies unchanged: the
point and seed offsets are fixed before the chart, the fixed frame of the ramp is charged to
the seed allowance and the regular steps pay the Taylor allowance.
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

local instance resetChargeSky : InterpolationSystem := recovery.sky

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
variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

open OperandCosts

variable (input : ∀ j, s.ResetDigits j) (b : ChartRoute v i Y K o) (l : ℕ)
    (u : s.Terminal Y K l)
    {N' : ℕ} (perm : Fin N' ≃ Fin N)
    {m₀ : ℕ} (c : Cutoffs k (Flags.Amplitude.dyadic m₀) (τ l) r)
    {F H g C₀ C : ℝ}

set_option maxHeartbeats 400000 in
/-- **The four charges of a reset bank** with a shared terminal fare: the point and seed
offsets of the request, the fixed frame of the ramp added to the seed allowance, and the
slope payments on each axis from the four independent slope hypotheses. -/
theorem reset_shared_charges (ramp regular : GrowthBudget K b.p)
    (hcount : (Fintype.card Y : ℝ) ≤ F)
    (hsplit : ∃ fixed moving : GrowthBudget K b.p, ramp = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = ramp.h ∧ fixed.offset ≤ C₀ ∧
      moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (hreg : regular.offset ≤ C * ((1 + 2 ^ c.taylor) * k)) (hprice : (s.extra : ℝ) * C ≤ g) :
    ∃ ch : Charges (s.resetBanks input b l u perm (sharedFare s.extra ramp regular)) F H g
        (v.pointOffset i) (v.seedOffset i + C₀) c,
      ∀ (y : Y) (X₁ X₂ : ℝ),
        AxisCharge g X₁ X₂ ((b.pointBudget s.b.n l).slope y) (b.S y) →
        AxisCharge g X₁ X₂ ((b.seedBudget s.b.n l).slope y) (b.S y) →
        AxisCharge g X₁ X₂ (ramp.slope y) (b.S y) →
        AxisCharge g X₁ X₂ (regular.slope y) (b.S y) → ch.Pays y X₁ X₂ := by
  obtain ⟨fixed, moving, eq, hf, hm, hfixed, hmoving⟩ := hsplit
  have ht : (regular.dilate s.extra).offset ≤ g * ((1 + 2 ^ c.taylor) * k) := by
    rw [dilate_offset]
    refine (mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    have hk : 2 ≤ k := a.c.large
    exact mul_le_mul_of_nonneg_right hprice (by positivity)
  let A := s.resetBanks input b l u perm (sharedFare s.extra ramp regular)
  have he : A.s = (b.pointBudget s.b.n l).merge ((b.seedBudget s.b.n l).merge
      (ramp.merge (regular.dilate s.extra))) := rfl
  refine ⟨Charges.of_split (A := A) (c := c) (b.pointBudget s.b.n l) (b.seedBudget s.b.n l)
    ramp fixed moving (regular.dilate s.extra) hcount he eq (b.pointBudget_offset _ _).le
    (b.seedBudget_offset _ _).le hfixed hmoving ht, ?_⟩
  intro y X₁ X₂ hp hs hr h
  exact Charges.pays_of_split (A := A) (c := c) (b.pointBudget s.b.n l) (b.seedBudget s.b.n l)
    ramp fixed moving (regular.dilate s.extra) hcount he eq (b.pointBudget_offset _ _).le
    (b.seedBudget_offset _ _).le hfixed hmoving ht hf hm y hp hs hr h

set_option maxHeartbeats 400000 in
/-- **The ordinary test on a reset bank** at the point offset and the seed offset plus the
fixed ramp frame, from the four slope payments at the common height on every axis. -/
theorem reset_common (ramp regular : GrowthBudget K b.p) {s' : ℝ}
    (hk : 2 ≤ k) (hg : 0 < g) (hH : 0 < H)
    (hcount : (Fintype.card Y : ℝ) ≤ F)
    (hsplit : ∃ fixed moving : GrowthBudget K b.p, ramp = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = ramp.h ∧ fixed.offset ≤ C₀ ∧
      moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)))
    (hreg : regular.offset ≤ C * ((1 + 2 ^ c.taylor) * k)) (hprice : (s.extra : ℝ) * C ≤ g)
    (pays : ∀ y : Y,
      AxisCharge g H (k ^ s') ((b.pointBudget s.b.n l).slope y) (b.S y) ∧
      AxisCharge g H (k ^ s') ((b.seedBudget s.b.n l).slope y) (b.S y) ∧
      AxisCharge g H (k ^ s') (ramp.slope y) (b.S y) ∧
      AxisCharge g H (k ^ s') (regular.slope y) (b.S y)) :
    Common (s.resetBanks input b l u perm (sharedFare s.extra ramp regular)) F H s' g
      (v.pointOffset i) (v.seedOffset i + C₀) c := by
  obtain ⟨ch, hp⟩ := s.reset_shared_charges input b l u perm c ramp regular hcount hsplit hreg
    hprice
  exact ch.common hk hg hH fun y =>
    hp y H (k ^ s') (pays y).1 (pays y).2.1 (pays y).2.2.1 (pays y).2.2.2

set_option maxHeartbeats 400000 in
/-- For the monomial ramp the split comes from the local cost formula, as in
`ramp_charges`. -/
theorem reset_ramp_charges [DecidableEq Y] (x y : Y) (j R : ℕ) [NeZero R] (A : Type)
    [Fintype A] (w₀ regular : GrowthBudget K b.p) (hcount : (Fintype.card Y : ℝ) ≤ F)
    (hm : (2 : ℝ) ^ m₀ ≤ k) (hx : R * j = (b.p x : ℕ)) (hy : R * j = (b.p y : ℕ))
    (hw : ∀ v σ, w₀.b v σ = ScalarGates.unitCost v R A (2 ^ c.taylor) (b.p x) (b.p y) j j)
    {g₀ : ℝ} (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g) (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (b.p x : ℕ)) + 2 * (1 + Real.log (b.p y : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H)
    (hframe : frameBound R A ≤ C₀)
    (hreg : regular.offset ≤ C * ((1 + 2 ^ c.taylor) * k)) (hprice : (s.extra : ℝ) * C ≤ g) :
    let ramp := rampPrice (2 ^ c.taylor) x y j R w₀
    ∃ ch : Charges (s.resetBanks input b l u perm (sharedFare s.extra ramp regular)) F H g
        (v.pointOffset i) (v.seedOffset i + C₀) c,
      ∀ (z : Y) (X₁ X₂ : ℝ),
        AxisCharge g X₁ X₂ ((b.pointBudget s.b.n l).slope z) (b.S z) →
        AxisCharge g X₁ X₂ ((b.seedBudget s.b.n l).slope z) (b.S z) →
        AxisCharge g X₁ X₂ (w₀.slope z) (b.S z) →
        AxisCharge g X₁ X₂ (regular.slope z) (b.S z) → ch.Pays z X₁ X₂ := by
  intro ramp
  obtain ⟨fixed, moving, he, hf, hs, hfixed, hmov⟩ :=
    rampPrice_split c a.c.large hm x y j R A w₀ hx hy hw hg₀ hH hmesh
  have hcost : moving.offset ≤ g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) := by
    have hlog : 0 ≤ Real.log (2 * (2 : ℝ) ^ c.moving) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))
    exact hmov.trans (mul_le_mul_of_nonneg_right hg (by positivity))
  obtain ⟨ch, pays⟩ := s.reset_shared_charges input b l u perm c ramp regular hcount
    ⟨fixed, moving, he, hf, hs, hfixed.trans hframe, hcost⟩ hreg hprice
  refine ⟨ch, fun z X₁ X₂ hp hs hr ht => pays z X₁ X₂ hp hs ?_ ht⟩
  have eq : ramp.slope z = w₀.slope z := by
    unfold ramp
    rw [GrowthBudget.slope, rampPrice_h]
    rfl
  rw [eq]
  exact hr

set_option maxHeartbeats 400000 in
/-- **All non-H tests on a reset bank** use the same two charges at every axis, as in
`ramp_common` for the chart banks: the ordinary test at the point offset and the seed
offset plus the ramp frame. -/
theorem reset_ramp_common [DecidableEq Y] (x y : Y) (j R : ℕ) [NeZero R] (A : Type)
    [Fintype A] (w₀ regular : GrowthBudget K b.p) (hcount : (Fintype.card Y : ℝ) ≤ F)
    (hm : (2 : ℝ) ^ m₀ ≤ k) (hx : R * j = (b.p x : ℕ)) (hy : R * j = (b.p y : ℕ))
    (hw : ∀ v σ, w₀.b v σ = ScalarGates.unitCost v R A (2 ^ c.taylor) (b.p x) (b.p y) j j)
    {g₀ : ℝ} (hg₀ : 0 ≤ g₀) (hg : g₀ + 4 ≤ g)
    (hframe : frameBound R A ≤ C₀)
    (hreg : regular.offset ≤ C * ((1 + 2 ^ c.taylor) * k)) (hprice : (s.extra : ℝ) * C ≤ g)
    {t : ℝ} (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (b.p x : ℕ)) + 2 * (1 + Real.log (b.p y : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H)
    (pay : ∀ z, b.PaidAt w₀ regular z g H (k ^ t)) :
    Common (s.resetBanks input b l u perm
        (sharedFare s.extra (rampPrice (2 ^ c.taylor) x y j R w₀) regular)) F H t g
      (v.pointOffset i) (v.seedOffset i + C₀) c := by
  obtain ⟨ch, rates⟩ := s.reset_ramp_charges input b l u perm c x y j R A w₀ regular hcount
    hm hx hy hw hg₀ hg hH hmesh hframe hreg hprice
  refine ch.common a.c.large (by linarith only [hg₀, hg]) (zero_lt_one.trans_le hH) ?_
  intro z
  obtain ⟨hp, hw, hr⟩ := pay z
  obtain ⟨hm, hs⟩ := hp.charges s.b.n l
  exact rates z _ _ hm hs hw hr

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
