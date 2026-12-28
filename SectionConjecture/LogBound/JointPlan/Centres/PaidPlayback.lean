import SectionConjecture.LogBound.PolynomialCopies.ModelInversePrice
import SectionConjecture.LogBound.JointPlan.Centres.FactorialLayout
import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice

/-!
# Pay for replacing the packed Taylor tape by the encoded tape

The inverse price is taken on the Taylor side. Bound its coefficients
by comparison with the small physical lifts. The same standard tape
then witnesses both changes of columns, with the actual encoded matrix
in the second position.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows
open PadicSchanuel.Polylogarithm PolynomialCopies FlagInterpolation Real

section Depth

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {k x : ℝ}

/-- A tape unchanged by the scalar encoding has the same allowance. -/
theorem PaidColumns.same (hk : 1 ≤ k) (F : Tape ℂ I) : PaidColumns n k x F F := by
  refine ⟨1, 1, F, isUnit_one, push_one F, push_one F, ?_, ?_⟩
  · intro i j
    rw [sub_self, norm_zero]
    exact (exp_pos _).le
  · intro i j
    rw [inv_one, Matrix.one_apply]
    split
    · rw [norm_one]
      exact one_le_pow₀ hk
    · rw [norm_zero]
      exact pow_nonneg (zero_le_one.trans hk) _

/-- Reduce the depth to that of the retained comparison before passing
to the nonstandard flags. The same exponent covers the dormant list. -/
theorem PaidColumns.at_depth {F G : Tape ℂ I} {ε C : ℝ} (hk : 1 ≤ k)
    (active : PaidColumns n k (k ^ (1 + ε)) F G) (hc : C ≤ k ^ ε) (dormant : Tape ℂ I) :
    PaidColumns n k (C * k) F G ∧ PaidColumns n k (C * k) dormant dormant := by
  have h : C * k ≤ k ^ (1 + ε) := by
    rw [rpow_add (zero_lt_one.trans_le hk), rpow_one, mul_comm k]
    exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans hk)
  obtain ⟨B, A, S, comp⟩ := active
  refine ⟨⟨B, A, S, comp.unit, comp.first, comp.second, ?_, comp.inv⟩, PaidColumns.same hk _⟩
  exact fun i j => (comp.diff i j).trans (exp_le_exp.mpr (by linarith only [h]))

end Depth

/-- A uniform allowance for replacing the model on one fixed register. -/
def PlaybackAllowance (s : Shape) (n : ℕ) : Prop :=
  ∀ {k x : ℝ}, 2 ≤ k → 0 ≤ x →
    ∀ (c : s.Code) (v : s.Q → ℂ) (G : s.Lifts ℂ), ‖v‖ ≤ k ^ 2 + 1 →
    (∀ o i m, ‖(s.lifts c v o i).coeff m‖ ≤ 1) →
    (∀ o i m, dist ((s.lifts c v o i).coeff m) ((G o i).coeff m) ≤ 1) →
    (∀ i j, dist ((s.flag c v).val i j) ((s.model v G).val i j) ≤ exp (-x)) →
    PaidColumns n k x (push (s.model v G).val (std fun l => (s.idx l : ℤ)))
      (push (s.flag c v).val (std fun l => (s.idx l : ℤ)))

theorem PlaybackAllowance.mono {s : Shape} {n m : ℕ} (price : PlaybackAllowance s n)
    (le : n ≤ m) : PlaybackAllowance s m := by
  intro k x hk hx c v G hv small near dist
  obtain ⟨B, A, S, h⟩ := price hk hx c v G hv small near dist
  exact ⟨B, A, S, h.unit, h.first, h.second, h.diff, fun i j =>
    (h.inv i j).trans (pow_le_pow_right₀ (by linarith : 1 ≤ k) le)⟩

/-- The exponent depends on the shape alone. -/
theorem playback_allowance (s : Shape) : ∃ n : ℕ, PlaybackAllowance s n := by
  obtain ⟨N, bound⟩ := model_inverse_near s
  refine ⟨3 * N, ?_⟩
  intro k x hk hx c v G hv small near error
  have h2 : 2 ≤ k ^ 2 + 1 := by nlinarith
  have poly : k ^ 2 + 1 ≤ k ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hk (sq_nonneg k)
    nlinarith
  refine ⟨(s.model v G).val, (s.flag c v).val, std (fun l => (s.idx l : ℤ)),
    (s.model v G).isUnit, rfl, rfl, ?_, ?_⟩
  · intro i j
    rw [← dist_eq_norm]
    exact (error i j).trans (exp_le_exp.mpr (by linarith))
  · intro i j
    rw [pow_mul]
    exact (bound _ h2 hv small near i j).trans (pow_le_pow_left₀ (by positivity) poly _)

/-- Choose one price before a marking selects the endpoint slots or the anchor. -/
theorem uniform_playback_allowance (V T W : FI) (h d : ℕ) {R : ℕ} (hR : 1 < R) :
    ∃ n : ℕ, ∀ (sel : Fin h → V.α) (a : Fin h),
      PlaybackAllowance ((FactorialColumns.parameters V T W hR sel a).layout (Request h d)).shape n := by
  classical
  choose n bound using fun z : (Fin h → V.α) × Fin h =>
    playback_allowance ((FactorialColumns.parameters V T W hR z.1 z.2).layout (Request h d)).shape
  obtain ⟨N, le⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, fun sel a => PlaybackAllowance.mono (bound (sel, a))
    (le (Set.mem_range_self (sel, a)))⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
