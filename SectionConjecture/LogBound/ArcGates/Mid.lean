import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Radical
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-!
# The middle endpoint of the arc gates

`pocode.tex` §18.6 ("Transporting the two lists together", l.402–418) and Lemma 23.1
(`lem:cost4`, `fxgrid.tex` l.157–171; addendum `prop:L231`): the two final arc gates move `w₀`
from `2` to `w_mid = 1 + θ - t` and on to `1`. The single new substitution in the arithmetic
estimates is `w_mid`. Its `N₀`-th root, for the common dyadic level `N₀`, is prescribed on the
arc by a chosen root `ρ` of `1 + θ` and the binomial expansion of `(1 - t/(1+θ))^{1/N₀}`.

Here `t` is one variable of a Puiseux ring in any finite set of variables, with any root order.

* `wMid θ = 1 + θ - t` and its root `wMidRoot N θ ρ = ρ · (1 - t/(1+θ))^{1/N}`
  (openai/math's `Puiseux.radical`), with `wMidRoot ^ N = wMid` (`wMidRoot_pow`).
* `bill_wMidRoot`: at a place `v`, the root and its inverse cost the offset
  `log ‖ρ‖_v + 𝟙_{v|∞}/N` with any slopes whose value at `t` is at least
  `10 · wild v N + log ‖(1+θ)⁻¹‖_v` (the binomial coefficients and the powers of `1/(1+θ)`).
  There is no pole in `t`.
* `slope_wMid_eq_zero`: at the chosen odd prime, where `N` is a power of two and `1 + θ` is a
  unit, the required slope in `t` is zero (pocode l.402–404: "Its powers with dyadic denominator
  dividing `N₀` add zero slope in `t` at the chosen place").
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real HahnSeries

variable {J K : Type} [Fintype J] [DecidableEq J] [Field K] [CharZero K] (e : J → ℕ+) (t : J)

/-- The exponent of `t` (to the first power) on the root mesh of `t`. -/
def tExp : J → ℤ := Pi.single t (e t : ℤ)

omit [Fintype J] [CharZero K] in
theorem tExp_pos : 0 < tExp e t := by
  refine Pi.lt_def.mpr ⟨fun j => ?_, t, ?_⟩
  · by_cases hj : j = t
    · subst hj; simp [tExp]
    · simp [tExp, hj]
  · simp [tExp]

/-- The arc parameter `t` as a Puiseux series. -/
def tVar : Puiseux J K := single (tExp e t) 1

/-- The middle endpoint `w_mid = 1 + θ - t`. -/
def wMid (θ : K) : Puiseux J K := C (1 + θ) - tVar e t

/-- The small part of `w_mid / (1 + θ) = 1 + f`, namely `f = -t / (1 + θ)`. -/
def midSmall (θ : K) : Puiseux J K := single (tExp e t) (-(1 + θ)⁻¹)

omit [Fintype J] [CharZero K] in
theorem based_midSmall (θ : K) : Based (midSmall e t θ) :=
  based_single (tExp_pos e t)

/-- The `N`-th root of `w_mid`: `ρ · (1 - t/(1+θ))^{1/N}`, for a root `ρ` of `1 + θ`. -/
def wMidRoot (N : ℕ) (θ ρ : K) (hρ : ρ ≠ 0) : (Puiseux J K)ˣ :=
  Units.map (C : K →+* Puiseux J K).toMonoidHom (Units.mk0 ρ hρ) *
    Puiseux.radical N (midSmall e t θ)

theorem wMidRoot_val (N : ℕ) (θ ρ : K) (hρ : ρ ≠ 0) :
    (wMidRoot e t N θ ρ hρ : Puiseux J K) =
      C ρ * (Puiseux.radical N (midSmall e t θ) : Puiseux J K) := rfl

/-- The root is a root: `wMidRoot ^ N = w_mid`. -/
theorem wMidRoot_pow (N : ℕ) [NeZero N] (θ ρ : K) (hρ : ρ ≠ 0) (hN : ρ ^ N = 1 + θ) :
    (wMidRoot e t N θ ρ hρ : Puiseux J K) ^ N = wMid e t θ := by
  have h1 : (1 + θ) ≠ 0 := by rw [← hN]; exact pow_ne_zero _ hρ
  rw [wMidRoot_val, mul_pow, radical_pow (based_midSmall e t θ), ← map_pow, hN, mul_add,
    mul_one, wMid, sub_eq_add_neg, midSmall, tVar, C_mul_eq_smul, ← single_neg]
  congr 1
  ext a
  simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs <;> simp [h1]

variable {e t} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : J → ℝ}

omit [CharZero K] in
/-- The small part costs `-10 · wild v N` when the slope in `t` pays for the binomial
coefficients and the powers of `1/(1+θ)`. -/
theorem bill_midSmall (N : ℕ) (θ : K) (h1 : 1 + θ ≠ 0)
    (ht : 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ h t) :
    Bill e v σ h 0 (-10 * wild v N) (midSmall e t θ) := by
  refine bill_single (by simpa using (tExp_pos e t).le) ?_
  have hd : depth e h (tExp e t + 0) = h t := by
    rw [add_zero, depth, Finset.sum_eq_single t]
    · simp [tExp]
    · intro j _ hj; simp [tExp, hj]
    · simp
  rw [hd, map_neg, norm_neg]
  have hpos : 0 < ‖σ (1 + θ)⁻¹‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (inv_ne_zero h1))
  calc ‖σ (1 + θ)⁻¹‖ = exp (log ‖σ (1 + θ)⁻¹‖) := (exp_log hpos).symm
    _ ≤ exp (-10 * wild v N + h t) := exp_le_exp.mpr (by linarith)

/-- **The price of the root of `w_mid`.** At a place `v`, with slopes `h` whose value at `t`
pays for the binomial series, the root of `w_mid` and its inverse cost the offset
`log ‖ρ‖_v + 𝟙_{v|∞} / N` (and `-log ‖ρ‖_v + 𝟙_{v|∞} / N`). There is no pole. -/
theorem bill_wMidRoot (N : ℕ) [NeZero N] (θ ρ : K) (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0)
    (ht : 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ h t) :
    Bill e v σ h 0 (log ‖σ ρ‖ + infinity v / N) (wMidRoot e t N θ ρ hρ : Puiseux J K) ∧
    Bill e v σ h 0 (log ‖σ ρ⁻¹‖ + infinity v / N)
      ((wMidRoot e t N θ ρ hρ)⁻¹ : (Puiseux J K)ˣ) := by
  have hs := bill_midSmall (e := e) (t := t) (h := h) N θ h1 ht
  have hρ' : 0 < ‖σ ρ‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hρ)
  have hρi : 0 < ‖σ ρ⁻¹‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (inv_ne_zero hρ))
  refine ⟨?_, ?_⟩
  · rw [wMidRoot_val]
    simpa using (bill_C (e := e) (h := h) (σ := σ) (x := ρ) (b := log ‖σ ρ‖)
      (exp_log hρ').ge).mul (hs.radical (based_midSmall e t θ))
  · rw [wMidRoot, mul_inv, Units.val_mul]
    have hC : ((Units.map (C : K →+* Puiseux J K).toMonoidHom (Units.mk0 ρ hρ))⁻¹ :
        (Puiseux J K)ˣ).val = C ρ⁻¹ := by
      rw [← map_inv, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
      rfl
    rw [hC]
    simpa [add_comm] using (bill_C (e := e) (h := h) (σ := σ) (x := ρ⁻¹) (b := log ‖σ ρ⁻¹‖)
      (exp_log hρi).ge).mul (hs.radical_inv (based_midSmall e t θ))

omit [CharZero K] in
/-- **Zero slope in `t` at the chosen prime.** If `p ∤ N` (`N` a power of two, `p` odd) and
`1 + θ` is a unit at `v`, the slope required in `t` is zero, and the offset of the root is
`log ‖ρ‖_v = 0` when `ρ` is a unit too. -/
theorem slope_wMid_eq_zero {p : Nat.Primes} {σ : K →+* completedAt (some p)} {N : ℕ}
    (hN : ¬ p.val ∣ N) (θ : K) (hunit : ‖σ (1 + θ)‖ = 1) :
    10 * wild (some p) N + log ‖σ (1 + θ)⁻¹‖ = 0 := by
  rw [LocalEstimates.Facet.wild_coprime hN, map_inv₀, norm_inv, hunit]
  simp

end

end SectionConjecture.LogBound.ArcGates
