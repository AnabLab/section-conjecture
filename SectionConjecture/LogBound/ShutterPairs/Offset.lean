import SectionConjecture.LogBound.ShutterPairs.TwoLists
import SectionConjecture.LogBound.ScalarGates.Stored

/-!
# Offset of a shutter step

Pocode 148–193 and Proof-UniversalPrices §3. Express the two
root charges using the heights of their powers.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterPairs

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open LocalEstimates.Facet (Rate rate_infinity rate_wild rate_abs_log)
open ScalarGates ArcGates

variable {N : ℕ} [NeZero N] (A : Type) [Fintype A] (D : ℕ) {v : Option Nat.Primes}

/-- A single offset for the two directions of an arc step. The term
`l` bounds the sum of the absolute logarithms of the centre values. -/
def charge (N : ℕ) [NeZero N] (v : Option Nat.Primes) (l : ℝ) : ℝ :=
  unitCost v N A D N N 0 0 + 16 * D * wild v N +
    (1 + 2 * D) * l + (3 + 2 * D) * infinity v

private theorem z_le {b x : ℝ} (hx : 0 ≤ x) (hb : N * b ≤ x) :
    zCost v N b ≤ x + infinity v := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [zCost, mul_max_of_nonneg _ _ hN.le, mul_zero, mul_add, mul_div_cancel₀ _ hN.ne']
  exact max_le (add_nonneg hx (infinity_nonneg v)) (add_le_add_left hb _)

/-- The common offset pays for both frames, both translations and the
gap. At most one of the ends contributes a series root surcharge. -/
theorem cost_le {b c x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : N * b ≤ x)
    (hc : N * c ≤ y) (hl : x + y ≤ l + infinity v) :
    arcGateCost v N A D (10 * wild v N) b c ≤ charge A D N v l := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hmax : max ((N : ℝ) * (c + b)) 0 ≤ x + y := by
    rw [mul_add, add_comm (_ * c)]
    exact max_le (add_le_add hb hc) (add_nonneg hx hy)
  have hgap := (gapCost_le v (N * (c + b))).trans (add_le_add_left hmax _)
  simp only [arcGateCost, charge, unitCost, rampCost, Int.cast_zero, mul_zero, abs_zero,
    zero_div, zero_add]
  linarith only [z_le (v := v) hx hb, z_le (v := v) hy hc, hl,
    mul_le_mul_of_nonneg_left hmax hD, mul_le_mul_of_nonneg_left hgap hD,
    mul_le_mul_of_nonneg_left hl hD]

variable {K : Type} [Field K]

/-- The logarithms depend on the two centre values, so the offset
is independent of the choice of roots. -/
def offset (N : ℕ) [NeZero N] (θ : K) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : ℝ :=
  charge A D N v (|log ‖σ 2‖| + |log ‖σ (1 + θ)‖|)

theorem rate_offset [NumberField K] (N : ℕ) [NeZero N] (θ : K) :
    Rate K (offset A D N θ)
      (2 * (Fintype.card (A × ZMod N) + 1) * (1 + log N) + 20 * D * (1 + log N) +
        (2 * (Fintype.card A * log (archConst N * (1 + N)) +
          Fintype.card (A × ZMod N) * log N + log N) + D * log 2 + 9 * D + 3) +
        (1 + 2 * D) * (2 * height (2 : K) + 2 * height (1 + θ))) := by
  have h := (((rate_unitCost (N := N) K A D N N 0 0).add
    ((rate_wild K N).scale (show (0 : ℝ) ≤ 16 * D by positivity))).add
    (((rate_abs_log (2 : K)).add (rate_abs_log (1 + θ))).scale
      (show (0 : ℝ) ≤ 1 + 2 * D by positivity))).add
    ((rate_infinity K).scale (show (0 : ℝ) ≤ 3 + 2 * D by positivity))
  convert h using 1
  · rfl
  simp only [Int.cast_zero, mul_zero, abs_zero, zero_div]
  ring

end
end SectionConjecture.LogBound.ShutterPairs
