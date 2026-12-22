import SectionConjecture.LogBound.Kummer
import SectionConjecture.LogBound.Scales.Range
import SectionConjecture.LogBound.Scales.Rounding

/-!
# One range and one sequence for the Kummer and packet estimates

Choose the rational constants in (12.2) before the interpolation orders.
The two small parameters ε and λ₀ may be equal. The projection need only
be suitable frequently. The dyadic index bound, the packet at that same
index and the integral powers are retained on one increasing sequence.
-/

open Filter SAV

namespace SectionConjecture.LogBound

noncomputable section

namespace Scales

theorem Band.alpha_pos (b : Band) : 0 < b.α := by
  unfold Band.α
  linarith [b.gamma.2]

/-- Range conditions in (12.2) (`eq:scales`). Here h is the rank of the
period block and C₁ is a fixed upper bound for the doubling exponent. -/
structure Window (h C₁ : ℕ) extends Band where
  gamma_rat : ∃ q : ℚ, γ = q
  lambda_rat : ∃ q : ℚ, lambda₀ = q
  rank : (h : ℝ) * (lambda₀ + lambda₀) < toBand.upper
  chart : (1 + (C₁ : ℝ)) * lambda₀ < toBand.τ₁ / 4

theorem Window.choose (h C₁ : ℕ) (hh : 2 ≤ h) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ w : Window h C₁, w.γ < γ := by
  obtain ⟨g, hg, hg'⟩ := exists_rat_btwn hγ
  have h' : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨q, hq, h₀⟩ := exists_rat_btwn (show (0 : ℝ) <
    min (g / 1600 / (2 * h) : ℝ) (g / 1600 / 2 / 10 / 4 / (1 + (C₁ : ℝ))) by positivity)
  have hr : (h : ℝ) * (q + q : ℝ) < g / 1600 := by
    rw [show (h : ℝ) * (q + q : ℝ) = q * (2 * h : ℝ) by ring]
    exact (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h₀).1
  have hc : (1 + (C₁ : ℝ)) * q < g / 1600 / 2 / 10 / 4 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp h₀).2
  exact ⟨⟨Band.of_rank hh ⟨hg, hg'.trans hγ'⟩ hq hq hr,
    ⟨g, rfl⟩, ⟨q, rfl⟩, hr, hc⟩, hg'⟩

end Scales

variable {p : ℕ} [Fact p.Prime]

namespace Approximation.Centres

/-- In §11.1, decreasing γ only relaxes the height bound. The proportion
and all the embedding counts can be kept simultaneously. -/
theorem PacketAt.weaken {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} {s : Centres x}
    {j : ℕ} {γ γ' c₀ : ℝ} (hj : s.PacketAt j γ c₀) (hK : 1 ≤ s.scale j) (h : γ' ≤ γ) :
    s.PacketAt j γ' c₀ := by
  obtain ⟨ρ, hρ, hu, hl, hgood⟩ := hj
  have hpow := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ s.scale j by exact_mod_cast hK)
      (sub_le_sub_left h 1)) hρ.le
  refine ⟨ρ, hρ, hu, hl.trans_le hpow, ?_⟩
  intro E _ _ C avoid ha
  obtain ⟨t, ht, hh, hs⟩ := hgood E C avoid ha
  exact ⟨t, ht, hh.trans hpow, hs⟩

end Approximation.Centres

namespace Counterexample.Coordinates.Prepared

open AV Scales

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u}

/-- Common indices for §§11–12. The parameters available before d and R
include the entire window for the two exponents a and s. -/
structure Stages (f : b.Fixed) (C₁ : ℕ) where
  window : Window (2 * f.π.a) C₁
  c₀ : ℝ
  pos : 0 < c₀
  round : Rounded b.model.centres.scale window.α (fun j =>
    b.Suitable f.π j (f.s j) ∧ b.model.centres.PacketAt j window.γ c₀)

namespace Stages

theorem choose (f : b.Fixed) (C₁ : ℕ) (ha : m ≤ f.π.a) : Nonempty (Stages f C₁) := by
  obtain ⟨γ, c₀, hγ, hγ', hc, hg⟩ := b.packets
  obtain ⟨w, hw⟩ := Window.choose (2 * f.π.a) C₁ (by have := x.positive; omega) hγ hγ'
  have hp : ∀ᶠ j in atTop, b.model.centres.PacketAt j w.γ c₀ := by
    filter_upwards [hg, b.model.centres.scales.eventually_ge_atTop 1] with j hj hk
    exact hj.weaken hk hw.le
  obtain ⟨r⟩ := Rounded.choose b.model.centres.scales w.alpha_pos (f.good.and_eventually hp)
  exact ⟨⟨w, c₀, hc, r⟩⟩

variable {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)

/-- Common binary exponent of N and the tower in §12.2. -/
def level (i : ℕ) : ℕ := ⌊r.window.lambda₀ * Real.logb 2 (r.round.k i)⌋₊

theorem index (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
    (2 : ℝ) ^ f.s (r.round.index i) ≤ (r.round.k i : ℝ) ^ ε :=
  r.round.subpower b.model.centres.scales r.window.alpha_pos
    (v := fun j => (2 : ℝ) ^ f.s j) f.small ε hε

/-- The quotient by the original Kummer index is eventually integral. -/
theorem divides : ∀ᶠ i in atTop, 2 ^ f.s (r.round.index i) ∣ (2 ^ r.level i : ℕ) := by
  filter_upwards [r.index _ r.window.positive, r.round.increasing.tendsto_atTop.eventually_gt_atTop 0]
    with i hi hk
  have h : (0 : ℝ) < r.round.k i := by exact_mod_cast hk
  have h₂ : 1 < (2 : ℝ) := by norm_num
  have hl := (Real.le_logb_iff_rpow_le h₂
    (Real.rpow_pos_of_pos h r.window.lambda₀)).mpr
    (show (2 : ℝ) ^ (f.s (r.round.index i) : ℝ) ≤ _ by simpa using hi)
  rw [Real.logb, Real.log_rpow h, mul_div_assoc, ← Real.logb] at hl
  exact Nat.pow_dvd_pow 2 (Nat.le_floor hl)

end Stages
end Counterexample.Coordinates.Prepared
end
end SectionConjecture.LogBound
