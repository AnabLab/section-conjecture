import SectionConjecture.LogBound.ShutterPairs.TwoLists

/-!
# The two unit centres at the selected place

Pocode 148–193. Use the smallness of the time value and oddness
to remove both root offsets in either direction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterPairs

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ScalarGates FullRows ArcGates
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open Equiv (Perm)
open scoped Classical

variable {K : Type} [Field K] {p : Nat.Primes} {N : ℕ} [NeZero N]
  {σ : K →+* completedAt (some p)} {θ c₂ ρ : K}

/-- The evaluated middle root is a unit at the selected place, even
though the choice of this root need not single out a particular sheet. -/
theorem middle_norm (hθ : ‖σ θ‖ < 1) (hρ : ρ ^ N = 1 + θ) : ‖σ ρ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
  have hl : ‖σ θ‖ < ‖(1 : completedAt (some p))‖ := by simpa using hθ
  rw [← norm_pow, ← map_pow, hρ, map_add, map_one, one_pow,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne', max_eq_left hl.le, norm_one]

theorem two_norm [HasFullValueGroup] (τ : completedAt (some p) →+* ℂ)
    (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1) (h₂ : c₂ ^ N = 2) :
    ‖σ c₂‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
  rw [← norm_pow, ← map_pow, h₂, ← hν, map_ofNat, map_ofNat, odd, one_pow]

variable {L : Type} [Fintype L] [DecidableEq L] [CharZero K]
  {e : L → ℕ+} {h : L → ℝ} {t : L}

/-- Both directions through the centre have zero offset. -/
theorem middle_bill (hr : ρ ≠ 0) (hρ : ρ ^ N = 1 + θ) (hθ : ‖σ θ‖ < 1)
    (hw : wild (some p) N = 0) (ht : 0 ≤ h t) :
    Bill e (some p) σ h 0 0 ((midCentre e t N θ ρ hr).root : Puiseux L K) ∧
    Bill e (some p) σ h 0 0 (((midCentre e t N θ ρ hr).root⁻¹ : (Puiseux L K)ˣ) :
      Puiseux L K) := by
  have h1 : 1 + θ ≠ 0 := hρ ▸ pow_ne_zero N hr
  have hru := middle_norm hθ hρ
  have ht' : 10 * wild (some p) N + log ‖σ (1 + θ)⁻¹‖ ≤ h t := by
    simpa [hw, ← hρ, map_inv₀, norm_inv, map_pow, norm_pow, hru] using ht
  simpa only [midCentre, infinity_of_wild hw, map_inv₀, norm_inv, hru, inv_one, log_one,
    zero_div, zero_add] using bill_wMidRoot (e := e) N θ ρ hr h1 ht'

omit [DecidableEq L] [CharZero K] in
theorem two_bill (hc : c₂ ≠ 0) (hu : ‖σ c₂‖ = 1) :
    Bill e (some p) σ h 0 0 ((twoCentre (L := L) c₂ hc).root : Puiseux L K) ∧
    Bill e (some p) σ h 0 0 (((twoCentre (L := L) c₂ hc).root⁻¹ : (Puiseux L K)ˣ) :
      Puiseux L K) := by
  simpa only [twoCentre, map_inv₀, norm_inv, hu, inv_one, log_one] using
    bill_constUnit (e' := e) (h' := h) (σ := σ) c₂ hc

omit [DecidableEq L] [CharZero K] in
theorem eval_two {z : L → completedAt (some p)} (hc : c₂ ≠ 0) :
    eval σ z ((twoCentre (L := L) c₂ hc).root : Puiseux L K) = σ c₂ :=
  eval_C c₂

end
end SectionConjecture.LogBound.ShutterPairs
