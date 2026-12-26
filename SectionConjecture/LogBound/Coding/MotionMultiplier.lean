import SectionConjecture.LogBound.Coding.MotionResponse
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The common fixed scalar in the two extra changes

Pocode 135–164. Expand the switch before clearing its coefficients.
One fixed integer absorbs all denominators of the switches, including
those of the fixed algebraic jets. It is chosen before the moving
prime-to-p denominator D of the truncated payload.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem fixed_integer {σ : Type} (f : MvPolynomial σ ℚ) :
    ∃ a : ℕ, 0 < a ∧ ∃ p : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) p = C (a : ℚ) * f := by
  obtain ⟨⟨p, m⟩, he⟩ := IsLocalization.surj ((nonZeroDivisors ℤ).map (C (σ := σ))) f
  obtain ⟨z, hz, hm⟩ := m.property
  have hz' : z ≠ 0 := nonZeroDivisors.ne_zero hz
  refine ⟨z.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr hz') _, C z * p, ?_⟩
  simp only [MvPolynomial.algebraMap_def, ← hm, map_C] at he
  rw [map_mul, map_C, ← he, ← map_natCast (algebraMap ℤ ℚ), Nat.cast_pow,
    Int.natCast_natAbs, sq_abs, map_pow, map_pow]
  ring

/-- Clear the coefficients of a fixed finite list of switches by a
single integer. The endpoints and orders may vary within the list. -/
theorem fixed_switches {n : ℕ} {ι : Type} [Fintype ι] (R : ι → ℕ)
    (U : ι → MvPolynomial (Key n) ℚ) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, ∃ s : MvPolynomial (Motion n) ℤ,
      map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt (U i) (switchPoly (R i)) := by
  classical
  choose d hd p hp using fun i => fixed_integer (-switchAt (U i) (switchPoly (R i)))
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  refine ⟨C (r : ℤ) * p i, ?_⟩
  rw [map_mul, map_C, hp, hr, Nat.cast_mul, map_mul]
  simp only [eq_intCast, Int.cast_natCast]
  ring

variable {n R D a : ℕ} {U f : MvPolynomial (Key n) ℚ}

/-- The movable denominator still appears exactly once, on the same
coordinate as for the unswitched input. -/
theorem clear_motion {s : MvPolynomial (Motion n) ℤ} {q : MvPolynomial (Key n) ℤ}
    (hs : map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly R))
    (hq : map (algebraMap ℤ ℚ) q = C (D : ℚ) * f) :
    map (algebraMap ℤ ℚ) (s * rename some q) = C (D : ℚ) * change R U (C (a : ℚ) * f) := by
  rw [map_mul, hs, map_rename, hq, change, map_mul, rename_C, map_mul, rename_C]
  ring

open Real
variable (g : EncodingParameters)

/-- At fixed jet order and fixed cleared switch the only growing
terms are the log price L of the cleared payload and R times log D. -/
def motionPrice (s : MvPolynomial (Motion n) ℤ) (D : ℕ) (L : ℝ) : ℝ :=
  log (1 + g.tune) + log (1 + g.R) + g.R * (log 2 + log D) + log (1 + ‖s‖) + L

variable {g} {s : MvPolynomial (Motion n) ℤ} {L : ℝ}

private theorem solvent_le (hD : 0 < D) (R : ℕ) :
    1 + R * (1 + (D : ℝ)) ^ R ≤ (1 + R : ℝ) * exp (R * (log 2 + log D)) := by
  have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  rw [exp_nat_mul, exp_add, exp_log (by norm_num), exp_log (by positivity), add_mul, one_mul]
  exact add_le_add (one_le_pow₀ (by linarith))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (Nat.cast_nonneg _))

/-- Explicit log price for the full seed from the shared cleared switch
and the separately cleared payload. -/
theorem motionPrice_bound (hD : 0 < D)
    (hs : map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly g.R))
    (hf : D * ‖f‖ ≤ exp L) :
    g.tune * ((1 + g.R * (1 + (D : ℝ)) ^ g.R) *
      (D * ‖change g.R U (C (a : ℚ) * f)‖)) ≤ exp (motionPrice g s D L) := by
  have he : change g.R U (C (a : ℚ) * f) = map (algebraMap ℤ ℚ) s * rename some f := by
    rw [change, hs, map_mul, rename_C]
    ring
  have h : ‖change g.R U (C (a : ℚ) * f)‖ ≤ ‖s‖ * ‖f‖ := by
    rw [he]
    exact norm_mul_le_of_le (norm_map (φ := algebraMap ℤ ℚ) (by simp) s).le (norm_rename_le ..)
  have hx : D * ‖change g.R U (C (a : ℚ) * f)‖ ≤ (1 + ‖s‖) * exp L := by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hf (by positivity) (by positivity)
  rw [motionPrice, exp_add, exp_add, exp_add, exp_add, exp_log (by positivity),
    exp_log (by positivity), exp_log (by positivity)]
  refine (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (mul_le_mul (solvent_le hD g.R) hx (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- The moving time degree is increased only by the fixed switch. -/
theorem motion_degree (R : ℕ) (U f : MvPolynomial (Key n) ℚ) :
    (change R U (C (a : ℚ) * f)).totalDegree ≤
      (switchAt U (switchPoly R)).totalDegree + f.totalDegree := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_neg]
  refine Nat.add_le_add_left ((totalDegree_rename_le _ _).trans
      ((totalDegree_mul _ _).trans ?_)) _
  rw [totalDegree_C, zero_add]

/-- A single choice of switch and payload bounds is enough for every
coordinate, with the binary reserve paid in its own coordinate. -/
theorem motion_room
    (hs : g.R ≤ g.k ^ (20 * g.a))
    (hc : (g.R : ℝ) + 1 ≤ g.k ^ (g.a / 8))
    (hw : ((switchAt U (switchPoly g.R)).totalDegree + f.totalDegree + 2 * g.N + 1 : ℕ) ≤
      g.k ^ spanPower true g.a) (q : ThetaLimit n) :
    ((motionRates g.R U (C (a : ℚ) * f) q + if q = .b then 2 * g.N else 0 : ℕ) : ℝ) ≤
      Calibration.band true g.k g.a q := by
  have he := motion_degree (a := a) g.R U f
  by_cases hj : q = .j
  · simpa [hj, motionRates, Calibration.band] using hs
  by_cases hq : q = .c
  · simpa [hq, motionRates, Calibration.band] using hc
  rw [show Calibration.band true g.k g.a q = g.k ^ spanPower true g.a by
    simp [Calibration.band, spanPower, hj, hq]]
  refine (Nat.cast_le.mpr ?_).trans hw
  cases q <;> simp only [motionRates, reduceCtorEq, ↓reduceIte] <;> first | contradiction | omega

end
end SectionConjecture.LogBound.Coding
