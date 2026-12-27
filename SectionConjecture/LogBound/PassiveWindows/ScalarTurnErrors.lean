import SectionConjecture.LogBound.PassiveWindows.JointCast
import SectionConjecture.LogBound.PriceChange.EndpointFee

/-!
# Replacing both ends of a scalar transport at one cast

Trcal 449–495 and trchoice 425–438. Estimate both outer scalar
endpoints at their respective recenterings on the same season.
The turned points may be chosen after the cast.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.JointCast
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r s : RecoveryOrders G F S)
  {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {Q : SeedTable}
  (e : SeedPreparation Q Y)
  [∀ R, WSpace (Dome F.C S R)]

/-- One large set before choosing the replica, the private phase
and the two turned endpoints. Take the finite intersection across
all markings before applying `prepare`. -/
theorem scalar_turn_errors (h : r.Hot) (hk : 1 < F.k)
    {J J' ε δ θ : ℝ} {z y : A Y} {x₀ x₁ : G Y}
    {a₀ a₁ : ∀ c : r.Cast, Dome F.C S (F.page c.n Y)}
    (p₀ : r.season.Plays x₀ a₀) (p₁ : r.season.Plays x₁ a₁)
    (room : (dist (thaw G J' z) x₀ + dist x₁ (thaw G J y)) /
      (ScaleCap.width * √(Real.log F.k)) + θ < 7 * ε / 128 - δ) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      ∀ x x', dist (s.adorn e c.n (a₀ c).val).cell x +
          dist x' (s.adorn e c.n (a₁ c).val).cell ≤ θ * signal F.k m →
        dist (s.target e J' c z).cell x + dist x' (s.target e J c y).cell ≤
          (7 * ε / 128 - δ) * signal F.k m := by
  obtain ⟨g, hg, hgr⟩ : ∃ g, 0 < g ∧ (dist (thaw G J' z) x₀ + dist x₁ (thaw G J y)) /
      (ScaleCap.width * √(Real.log F.k)) + θ + g = 7 * ε / 128 - δ :=
    ⟨_, sub_pos.mpr room, add_sub_cancel _ _⟩
  have l₀ := (h.promises.dist_lim (r.season.plays_act (thaw G J' z)) p₀).div_const
    (√(Real.log F.k))
  have l₁ := (h.promises.dist_lim p₁ (r.season.plays_act (thaw G J y))).div_const
    (√(Real.log F.k))
  have hg4 : 0 < g / 4 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp l₀ _ (half_pos hg4)).and
    (Metric.tendsto_nhds.mp l₁ _ (half_pos hg4))] with c hc m hm x x' hx
  obtain ⟨c₀, c₁⟩ := hc
  rw [Real.dist_eq] at c₀ c₁
  have n₀ : |dist (s.target e J' c z) (s.adorn e c.n (a₀ c).val) -
      dist (thaw G J' z) x₀ / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
        g / 4 * signal F.k m := by
    apply native_error hk hm
    rw [target, dist_adorn, mac, div_mul_eq_div_div]
    exact c₀
  have n₁ : |dist (s.adorn e c.n (a₁ c).val) (s.target e J c y) -
      dist x₁ (thaw G J y) / (ScaleCap.width * √(Real.log F.k)) * signal F.k m| <
        g / 4 * signal F.k m := by
    apply native_error hk hm
    rw [target, dist_adorn, mac, div_mul_eq_div_div]
    exact c₁
  have t₀ := dist_triangle (s.target e J' c z).cell (s.adorn e c.n (a₀ c).val).cell x
  have t₁ := dist_triangle x' (s.adorn e c.n (a₁ c).val).cell (s.target e J c y).cell
  rw [AuxiliaryCompletion.dist_cell] at t₀ t₁
  have hs := signal_pos hk m
  have key : (7 * ε / 128 - δ) * signal F.k m =
      dist (thaw G J' z) x₀ / (ScaleCap.width * √(Real.log F.k)) * signal F.k m +
        dist x₁ (thaw G J y) / (ScaleCap.width * √(Real.log F.k)) * signal F.k m +
          θ * signal F.k m + g * signal F.k m := by
    rw [← hgr]
    ring
  have := mul_pos hg hs
  linarith [(abs_lt.mp n₀).2, (abs_lt.mp n₁).2]

end
end SectionConjecture.LogBound.PassiveWindows.JointCast
