import SectionConjecture.LogBound.PriceChange.RoleRoute
import SectionConjecture.LogBound.OperandCosts.Charges
import SectionConjecture.LogBound.PriceRows.ProgramCalendars

/-!
# Payments on the common chart

Trchoice 6–22, 61–72, 166–203 and 259–262, trperiod 434–444. The depths of the common chart
are fixed upstream (`RoleSlots.Depths.common`, with `auxiliary` set to the scalar depth
before issuance). The sampling and ramp positions have depth `k ^ s`, the cusps, the deep
ramp and the perturbations have depth at least a fixed multiple of `k`, and nothing on the
common side uses time. The sampling exponent of an admitted mode is below one
(`Scales.Band.ProgramMode.exponent_le_one`). So with one constant `0 < c ≤ 1` fixed at issue,
every axis of the common route has depth at least `c * k ^ s` (`Depths.common_floor`), and
every original slope `v` with `v + 1 ≤ g * H` is paid on every axis with no rescaling once
`1 ≤ g * c` (`Depths.common_axisCharge`, `commonRoute_axisCharge`). The archimedean `+1` is
paid even at slope zero. With an upper bound `S ≤ C * k` at the three terminal positions,
the terminal charge of the ordinary schedule is at most `120 * C * (1 + extra) / k ^ 8`
(`terminal_charge_le`). This is the payment part of the ordinary bank of doubt 13
(`packetsTask`); its consumers are `ResetEntry.banks_paid_common` and `TerminalCharge`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OperandCosts

namespace Scales.Band

variable {B : Band} {N : ℕ}

/-- The sampling exponent of an admitted program mode is at most one (trperiod 434–444:
`s ≤ 1 - δ / 2 < 1`). -/
theorem ProgramMode.exponent_le_one (x : B.ProgramMode N) : x.exponent ≤ 1 := by
  have h := (B.margins x.admitted).1
  linarith [h.2.1, h.2.2.1, h.2.2.2]

end Scales.Band

namespace PriceChange.RoleSlots.Depths

variable {Δ : Type} (D : Depths) {k s c C g H v : ℝ}

/-- **The depth floor of the common chart.** With `1 ≤ k`, `s ≤ 1` and one constant
`0 < c ≤ 1` below the cusp, scalar and auxiliary depths divided by `k` and below the
perturbation and deep ramp coefficients, every axis has depth at least `c * k ^ s`. -/
theorem common_floor (hk : 1 ≤ k) (hs : s ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSs : c * k ≤ D.Ss.val) (hSm : c * k ≤ D.Sm.val) (haux : c * k ≤ D.auxiliary.val)
    (hdelta : c ≤ D.delta.val) (hdeep : c ≤ D.deep.val) :
    ∀ y : Common Δ, c * k ^ s ≤ D.common k s y := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hks : k ^ s ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hs
  have hpow : 0 < k ^ s := Real.rpow_pos_of_pos hk₀ s
  have hck : c * k ^ s ≤ c * k := mul_le_mul_of_nonneg_left hks hc.le
  have hself : c * k ^ s ≤ k ^ s := mul_le_of_le_one_left hpow.le hc₁
  intro y
  rcases y with (_ | _ | _) | (_ | (_ | _ | _) | _)
  · exact hck.trans hSs
  · exact hck.trans hSm
  · exact hself
  · exact hck.trans (mul_le_mul_of_nonneg_right hdelta hk₀.le)
  · exact hck.trans (mul_le_mul_of_nonneg_right hdeep hk₀.le)
  · exact hself
  · exact hck.trans haux

/-- **Every axis of the common chart is paid**, with no rescaling: an original slope `v`
with `v + 1 ≤ g * H` costs `AxisCharge g H (k ^ s) v` at the depth of any axis, once the
growth bound satisfies `1 ≤ g * c`. -/
theorem common_axisCharge (hk : 1 ≤ k) (hs : s ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSs : c * k ≤ D.Ss.val) (hSm : c * k ≤ D.Sm.val) (haux : c * k ≤ D.auxiliary.val)
    (hdelta : c ≤ D.delta.val) (hdeep : c ≤ D.deep.val) (hg : 1 ≤ g * c)
    (hv : v + 1 ≤ g * H) (y : Common Δ) :
    AxisCharge g H (k ^ s) v (D.common k s y) := by
  have hpow : 0 < k ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans_le hk) s
  have hg₀ : 0 ≤ g := by
    by_contra h
    nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge h) hc]
  refine AxisCharge.of_axis ⟨hpow, hv, ?_⟩
  calc k ^ s ≤ g * c * k ^ s := le_mul_of_one_le_left hpow.le hg
    _ = g * (c * k ^ s) := by ring
    _ ≤ g * D.common k s y :=
      mul_le_mul_of_nonneg_left (D.common_floor hk hs hc hc₁ hSs hSm haux hdelta hdeep y) hg₀

/-- **The depth ceiling of the common chart.** With `1 ≤ k`, `s ≤ 1`, `1 ≤ C`, the cusp,
scalar and auxiliary depths at most `C * k` and the perturbation and deep ramp coefficients
at most `C`, every axis has depth at most `C * k`. -/
theorem common_le (hk : 1 ≤ k) (hs : s ≤ 1) (hC : 1 ≤ C)
    (hSs : D.Ss.val ≤ C * k) (hSm : D.Sm.val ≤ C * k) (haux : D.auxiliary.val ≤ C * k)
    (hdelta : D.delta.val ≤ C) (hdeep : D.deep.val ≤ C) :
    ∀ y : Common Δ, D.common k s y ≤ C * k := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hks : k ^ s ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hs
  have hself : k ^ s ≤ C * k := hks.trans (le_mul_of_one_le_left hk₀.le hC)
  intro y
  rcases y with (_ | _ | _) | (_ | (_ | _ | _) | _)
  · exact hSs
  · exact hSm
  · exact hself
  · exact mul_le_mul_of_nonneg_right hdelta hk₀.le
  · exact mul_le_mul_of_nonneg_right hdeep hk₀.le
  · exact hself
  · exact haux

/-- The floor constant of the pitch schedule: the cusp, scalar and auxiliary depths are all
`C₀ * k` (`commonCuspsOfPitch`, with `auxiliary := Ss` from `cuspDepth`). -/
def pitchFloor (C₀ : ℝ) : ℝ := min 1 (min C₀ (min D.delta.val D.deep.val))

/-- The ceiling constant of the pitch schedule. -/
def pitchCeiling (C₀ : ℝ) : ℝ := max 1 (max C₀ (max D.delta.val D.deep.val))

theorem pitchFloor_pos {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < D.pitchFloor C₀ :=
  lt_min one_pos (lt_min hC₀ (lt_min D.delta.property D.deep.property))

/-- **Payments on the pitch schedule.** If the cusp, scalar and auxiliary depths are all
`C₀ * k`, every original slope `v` with `v + 1 ≤ g * H` is paid on every axis of the common
chart once `1 ≤ g * pitchFloor C₀`. -/
theorem pitch_axisCharge {C₀ : ℝ} (hC₀ : 0 < C₀) (hk : 1 ≤ k) (hs : s ≤ 1)
    (hSs : D.Ss.val = C₀ * k) (hSm : D.Sm.val = C₀ * k) (haux : D.auxiliary.val = C₀ * k)
    (hg : 1 ≤ g * D.pitchFloor C₀) (hv : v + 1 ≤ g * H) (y : Common Δ) :
    AxisCharge g H (k ^ s) v (D.common k s y) := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hc : D.pitchFloor C₀ * k ≤ C₀ * k :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hk₀
  have hdelta : D.pitchFloor C₀ ≤ D.delta.val :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdeep : D.pitchFloor C₀ ≤ D.deep.val :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact D.common_axisCharge hk hs (D.pitchFloor_pos hC₀) (min_le_left _ _)
    (hSs ▸ hc) (hSm ▸ hc) (haux ▸ hc) hdelta hdeep hg hv y

/-- **The depth ceiling on the pitch schedule**: every axis of the common chart has depth at
most `pitchCeiling C₀ * k`. -/
theorem pitch_common_le {C₀ : ℝ} (hk : 1 ≤ k) (hs : s ≤ 1)
    (hSs : D.Ss.val = C₀ * k) (hSm : D.Sm.val = C₀ * k) (haux : D.auxiliary.val = C₀ * k)
    (y : Common Δ) : D.common k s y ≤ D.pitchCeiling C₀ * k := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hc : C₀ * k ≤ D.pitchCeiling C₀ * k :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hk₀
  exact D.common_le hk hs (le_max_left _ _) (hSs ▸ hc) (hSm ▸ hc) (haux ▸ hc)
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) y

end PriceChange.RoleSlots.Depths

namespace PriceChange

/-- **The terminal charge of the ordinary schedule** (first case of `TerminalCharge`). If the
three terminal positions have depth at most `C * k` and `120 * C * (1 + extra) ≤ k ^ 8 * R₀`
at issue, the charge is at most `R₀`. -/
theorem terminal_charge_le {k C extra R₀ S₁ S₂ S₃ : ℝ} (hk : 0 < k) (hextra : 0 ≤ extra)
    (h₁ : S₁ ≤ C * k) (h₂ : S₂ ≤ C * k) (h₃ : S₃ ≤ C * k)
    (hC : 120 * C * (1 + extra) ≤ k ^ 8 * R₀) :
    60 * (S₁ + S₂) / k ^ 9 + extra * (60 * (S₁ + S₃) / k ^ 9) ≤ R₀ := by
  have hk9 : 0 < k ^ 9 := pow_pos hk 9
  have hA : 60 * (S₁ + S₂) ≤ 120 * C * k := by linarith
  have hB : extra * (60 * (S₁ + S₃)) ≤ extra * (120 * C * k) :=
    mul_le_mul_of_nonneg_left (by linarith) hextra
  rw [mul_div_assoc', ← add_div, div_le_iff₀ hk9]
  calc 60 * (S₁ + S₂) + extra * (60 * (S₁ + S₃))
      ≤ 120 * C * k + extra * (120 * C * k) := add_le_add hA hB
    _ = 120 * C * (1 + extra) * k := by ring
    _ ≤ k ^ 8 * R₀ * k := mul_le_mul_of_nonneg_right hC hk.le
    _ = R₀ * k ^ 9 := by ring

end PriceChange

end
end SectionConjecture.LogBound

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws
open scoped Grid Alphabet Classical

local instance commonPaymentsSky : InterpolationSystem := recovery.sky
local instance commonPaymentsRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

open OperandCosts PriceChange.RoleSlots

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
    {Δ K : Type} [Field K] [NumberField K] {o n : ℕ}
    {q : Orders} {D : Depths} {slots : PriceChange.RoleSlots.Slots Δ o n}
    {wind : Arc Δ → ℕ+} {shift : Arc Δ → Circle} {x : UnitAddTorus (Fin o)}
    {φ : K →+* qbar} {cover : v.FieldCover i φ} {hs : v.ScalarRoles i q D}

/-- **Every axis of the common route is paid.** On the route over the common chart, with the
sampling exponent of the array at most one, every original slope `v` with `v + 1 ≤ g * H`
costs `AxisCharge g H (k ^ e) v` at the route depth of every axis. -/
theorem commonRoute_axisCharge
    (u : ∀ j, (v.pairAt i j).moving.CommonRoles q D (e i.1 i.2) (slots.phase wind shift x))
    {c g H w : ℝ} (hk : 1 ≤ k) (he : e i.1 i.2 ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hSs : c * k ≤ D.Ss.val) (hSm : c * k ≤ D.Sm.val) (haux : c * k ≤ D.auxiliary.val)
    (hdelta : c ≤ D.delta.val) (hdeep : c ≤ D.deep.val) (hg : 1 ≤ g * c)
    (hw : w + 1 ≤ g * H) (y : Common Δ) :
    AxisCharge g H (k ^ e i.1 i.2) w
      ((v.commonRoute i q D slots wind shift x φ cover hs u).S y) :=
  D.common_axisCharge hk he hc hc₁ hSs hSm haux hdelta hdeep hg hw y

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
