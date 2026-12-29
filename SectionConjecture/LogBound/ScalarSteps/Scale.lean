import SectionConjecture.LogBound.ScalarSteps.MarkedStep
import SectionConjecture.LogBound.PriceBounds.SharedOrders
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursionProof

/-!
# One temperature and one Taylor order for both calculations

Use the order of the shared price calendar on the complex side too.
For any fixed positive fraction ρ of the paired signal, the height
2ρk⁹ puts this order in the allowed tuning interval. The fraction is
chosen before the large-scale and replica thresholds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison PriceBounds
open Schanuel Presentation Leakage
open PadicSchanuel Polylogarithm

variable {k ρ ε τ : ℝ} {m b n N : ℕ}

/-- The tuning inequalities on the actual physical order at one
cloud index. The factor from the extra three dyadic levels belongs
on both sides of the rescaling. -/
theorem paired_tuning (a : Cutoffs k ε b m) (hk : 2 ≤ k) (hp : 0 < ρ) :
    signal k (m + 3) * ρ ≤ tick b * (↑(2 ^ a.taylor : ℕ) : ℝ) * (2 * ρ * k ^ 9) ∧
    tick b * (↑(2 ^ a.taylor : ℕ) : ℝ) * (2 * ρ * k ^ 9) ≤
      4 * (signal k (m + 3) * ρ) := by
  have hx : 0 < k := by linarith
  have hs := signal_pos (show 1 < k by linarith) (m + 3)
  have ha := a.taylor_lower
  have hb := a.taylor_upper
  rw [temperature, div_lt_iff₀ (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
    div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at ha
  rw [temperature, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at hb
  push_cast
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ha.le hp.le).trans_eq ?_)
    · unfold signal
      ring
    · ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hb
      (show 0 ≤ 2 * ρ by positivity)).trans ?_)
    · ring
    · rw [show k * √(Real.log k) * (√2) ^ (m + 3) * (2 * ρ) =
        2 * (signal k (m + 3) * ρ) by unfold signal; ring]
      gcongr
      norm_num

namespace Calendar

variable (a : SharedOrders k N)

/-- A total cloud-indexed mode count. No arithmetic test uses the
fallback before the common calendar starts. -/
def width (m b : ℕ) : ℕ :=
  if hb : a.start ≤ b then 2 ^ (a.base b hb m).taylor else 1

theorem positive : 0 < width a m b := by
  unfold width
  split <;> positivity

/-- Any paired cutoff at any retained amplitude gives exactly this
width, even when selected after the amplitude is known. -/
theorem agree (h : n ≤ N) (hb : a.start ≤ b)
    (y : Cutoffs k (Flags.Amplitude.dyadic n) b m) :
    width a m b = 2 ^ y.taylor := by
  rw [width, dite_eq_left hb, ((a.base b hb m).agree y h).2]

variable {ι : Type} {w : ThermalScale ι}

/-- Tune on any cloud realizing this temperature, including one
with extra auxiliary indices. -/
theorem tuned (hk : 2 ≤ k) (hp : 0 < ρ) (m : ℕ)
    (j : ι → ℕ) (hj : Tendsto j w.U atTop)
    (temp : ∀ᶠ i in w.U, w.temp i = tick (j i)) :
    Tuned w (fun i => width a m (j i)) (signal k (m + 3) * ρ) (2 * ρ * k ^ 9) := by
  have hk' : 0 < k := by linarith
  refine ⟨mul_pos (signal_pos (by linarith) _) hp, by positivity, ?_⟩
  filter_upwards [hj.eventually (eventually_ge_atTop a.start), temp] with i h hi
  rw [hi, width, dite_eq_left h]
  exact paired_tuning (a.base (j i) h m) hk hp

end Calendar

/-- The exponent in the disk estimate is chosen before the boundary
exception. The same height works for every replica. -/
theorem eventual_disks (s : Shape) (C : ℕ) (hp : 0 < ρ) :
    ∃ K : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ k : ℝ in atTop,
      100 ≤ 2 * ρ * k ^ 9 ∧ DiskEstimates s C K τ (2 * ρ * k ^ 9) := by
  obtain ⟨K, hK⟩ := MarkedDisk.of_estimates s C
  have grow : Tendsto (fun k : ℝ => 2 * ρ * k ^ 9) atTop atTop :=
    (tendsto_pow_atTop (by decide : 9 ≠ 0)).const_mul_atTop (by positivity)
  exact ⟨K, fun τ hτ => grow.eventually ((eventually_ge_atTop 100).and (hK τ hτ))⟩

/-- Set the allowance in the units of the list before the terminal
three levels are installed. -/
theorem exists_fraction (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℝ, 2 ≤ k → ∀ m : ℕ,
      3 * 10^6 * (signal k (m + 3) * ρ) ≤ ε * signal k m := by
  refine ⟨ε / (3 * 10^6 * (√2)^3), by positivity, fun k _ m => ?_⟩
  unfold signal
  rw [pow_add]
  exact le_of_eq (by field_simp)

/-- Choose the tolerances after the two tail thresholds. The first
one is selected at tolerance ρ/2, the second at tolerance ζ/2.
The menu exponent works independently of both choices. -/
theorem schedule (s : Shape) (C : ℕ) (hp : 0 < ρ) :
    ∃ K : ℕ, ∀ t : ℝ, 0 < t → ∃ ζ : ℝ, 0 < ζ ∧ ∀ T : ℝ, 0 < T →
      ∀ B : ℝ, 0 < B → ∃ τ : ℝ, ErrorBudget ρ t T (B * 2) ζ τ τ ∧
        ∀ᶠ k : ℝ in atTop, 100 ≤ 2 * ρ * k ^ 9 ∧
          DiskEstimates s C K τ (2 * ρ * k ^ 9) := by
  obtain ⟨K, hK⟩ := eventual_disks s C hp
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨ζ, hζ, hh⟩ := exists_errorBudget hp ht
  refine ⟨ζ, hζ, fun T hT B hB => ?_⟩
  obtain ⟨τ, hτ, q⟩ := hh T hT (B * 2) (by positivity)
  exact ⟨τ, q, hK τ hτ⟩

/-- The chosen height eventually accommodates logarithms bounded by
any fixed multiple of k⁴. It only demands polynomially large orders
from the roots. -/
theorem height_range (hp : 0 < ρ) (L : ℝ) :
    ∀ᶠ k : ℝ in atTop, k ≤ 2 * ρ * k ^ 9 ∧
      L * k ^ 4 ≤ 2 * ρ * k ^ 9 / 100 ∧ 2 * ρ * k ^ 9 ≤ k ^ 10 := by
  have grow : Tendsto (fun k : ℝ => 2 * ρ * k ^ 5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * ρ),
    grow.eventually (eventually_ge_atTop (max 1 (100 * L)))] with k hk hk' h
  have hn : 0 ≤ k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hz := (le_max_left ..).trans h
    exact (pow_one k).symm.trans_le ((pow_le_pow_right₀ hk (by decide : 1 ≤ 4)).trans
      ((le_mul_of_one_le_left (by positivity : 0 ≤ k ^ 4) hz).trans_eq (by ring)))
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    have hz := (le_max_right ..).trans h
    exact (show L * k ^ 4 * 100 = 100 * L * k ^ 4 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ k ^ 4)).trans_eq (by ring))
  · exact (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ k ^ 9)).trans_eq (by ring)

/-- The code bound, endpoint caps and dyadic order suffice
simultaneously at any height in this range. -/
theorem height_inputs {s : Shape} {c : s.Code} {K C : ℕ} {L H : ℝ} {u : s.Q → ℂ}
    (hk : 0 ≤ k) (range : k ≤ H ∧ L * k ^ 4 ≤ H / 100 ∧ H ≤ k ^ 10)
    (code : s.CodeBounds c (k ^ C)) (size : ∀ j, ‖u j‖ ≤ L * k ^ 4)
    (letters : ∀ a ∈ s.support c, ‖spin (dot a u)‖ ≤ 1 / 2)
    (order : k ^ (10 * K) ≤ N) :
    s.CodeBounds c (H ^ C) ∧ s.AdmissibleEndpoint c H u ∧ H ^ K ≤ (N : ℝ) := by
  have hH := hk.trans range.1
  refine ⟨code.mono (pow_le_pow_left₀ hk range.1 _),
    ⟨fun j => (size j).trans range.2.1, letters⟩, ?_⟩
  rw [pow_mul] at order
  exact (pow_le_pow_left₀ hH range.2.2 _).trans order

end

end SectionConjecture.LogBound.ScalarSteps
