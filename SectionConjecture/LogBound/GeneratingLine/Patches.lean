import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import SectionConjecture.LogBound.GeneratingLine.Formula
import SectionConjecture.LogBound.GeneratingLine.Diameter

/-!
Rational corrections on separated disks. Each numerator is scaled by
`w²(w - 1)` to preserve the cusp jet and the auxiliary value. The denominator
is real and at least one on the diameter. Outside the disk, its norm
grows uniformly as the exponent increases.
-/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

/-- A rational correction vanishing to second order at zero and at the
auxiliary point to first order. -/
structure Patch (E : Type) [Field E] (ι : Type) where
  D : E[X]
  A : ι → E[X]
  at_zero : D.eval 0 ≠ 0
  at_one : D.eval 1 ≠ 0

def Patch.val (Q : Patch E ι) (w : ℂ) : ι → ℂ :=
  fun i => w ^ 2 * (w - 1) * aeval w (Q.A i) / aeval w Q.D

/-- Bring two fractions to a common denominator, preserving the exact
dependence on the horizontal parameters. -/
def Formula.plus (P : Formula c v) (Q : Patch E ι) : Formula c v where
  D := P.D * Q.D
  B := P.B * Q.D
  A i := P.A i * Q.D + (X - 1) * Q.A i * P.D
  at_zero := by rw [eval_mul]; exact mul_ne_zero P.at_zero Q.at_zero
  at_one := by rw [eval_mul]; exact mul_ne_zero P.at_one Q.at_one
  cancel := by simp [P.cancel]
  aux i := by simp [P.aux, mul_assoc]

omit [Fintype ι] in
theorem Formula.plus_apply (P : Formula c v) (Q : Patch E ι) (w : ℂ)
    (hP : aeval w P.D ≠ 0) (hQ : aeval w Q.D ≠ 0) (b : ι → ℂ) :
    (P.plus Q).atPoint b w = P.atPoint b w + Q.val w := by
  ext i : 1
  simp only [Formula.atPoint, Formula.plus, Patch.val, Pi.add_apply, map_add,
    map_mul, map_sub, aeval_X, map_one]
  field_simp
  ring

omit [Fintype ι] in
/-- Add all corrections over one denominator. The set of test arguments
includes every point of every loop, including the connecting arcs. -/
theorem Formula.plus_sum {J : Type} (S : Set ℂ) (P : Formula c v)
    (hP : ∀ w ∈ S, aeval w P.D ≠ 0) (Q : J → Patch E ι)
    (hQ : ∀ j, ∀ w ∈ S, aeval w (Q j).D ≠ 0) (s : Finset J) :
    ∃ R : Formula c v, ∀ w ∈ S, aeval w R.D ≠ 0 ∧
      ∀ b, R.atPoint b w = P.atPoint b w + ∑ j ∈ s, (Q j).val w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨P, fun w hw => ⟨hP w hw, by simp⟩⟩
  | @insert j s hj ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R.plus (Q j), fun w hw => ⟨?_, ?_⟩⟩
    · change aeval w (R.D * (Q j).D) ≠ 0
      rw [map_mul]
      exact mul_ne_zero (hR w hw).1 (hQ j w hw)
    · intro b
      rw [Formula.plus_apply R (Q j) w (hR w hw).1 (hQ j w hw), (hR w hw).2,
        Finset.sum_insert hj, add_comm ((Q j).val w), add_assoc]

open Filter Topology

private theorem real_denom (s : ℝ) (n : ℕ) :
    1 ≤ ‖(1 : ℂ) + (s : ℂ) ^ (2*n)‖ := by
  have h : 0 ≤ s ^ (2*n) := by rw [pow_mul]; positivity
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

def Patch.localize (a n : ℕ) (A : ι → E[X]) : Patch E ι where
  D := 1 + (X - C (a : E)) ^ (2*n)
  A := A
  at_zero := by
    intro h
    have e := congrArg (algebraMap E ℂ) h
    have hn := real_denom (0 - (a : ℝ)) n
    simp only [eval_add, eval_one, eval_pow, eval_sub, eval_X, eval_natCast,
      map_add, map_one, map_zero, map_pow, map_sub, map_natCast] at e
    rw [Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_natCast, e, norm_zero] at hn
    exact one_pos.not_ge hn
  at_one := by
    intro h
    have e := congrArg (algebraMap E ℂ) h
    have hn := real_denom (1 - (a : ℝ)) n
    simp only [eval_add, eval_one, eval_pow, eval_sub, eval_X, eval_natCast,
      map_add, map_one, map_zero, map_pow, map_sub, map_natCast] at e
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast, e, norm_zero] at hn
    exact one_pos.not_ge hn

omit [Fintype ι] in
theorem Patch.localize_eval (a n : ℕ) (A : ι → E[X]) (w : ℂ) :
    aeval w (localize a n A).D = 1 + (w - a) ^ (2*n) := by
  simp [localize]

/-- A common exponent makes an entire correction small on the compact
union of all portions outside its own disk. -/
theorem Patch.outside (a : ℕ) (A : ι → E[X]) (S : Set ℂ) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ S, 2 ≤ ‖w - a‖ →
      aeval w (localize a n A).D ≠ 0 ∧ ‖(localize a n A).val w‖ < ε := by
  let N (w : ℂ) (i : ι) := w ^ 2 * (w - 1) * aeval w (A i)
  have hN : Continuous N := continuous_pi fun i =>
    ((continuous_id.pow 2).mul (continuous_id.sub continuous_const)).mul
      (A i).continuous_aeval
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hN.continuousOn
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ)^2)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop (|M| / ε + 1))] with n hn
  intro w hw ha
  have hd : |M| / ε < ‖aeval w (localize a n A).D‖ := by
    rw [localize_eval]
    have hb := norm_sub_le (1 + (w - a) ^ (2*n)) (1 : ℂ)
    rw [add_sub_cancel_left, norm_one, norm_pow] at hb
    have hg := pow_le_pow_left₀ (by norm_num) ha (2*n)
    change |M| / ε + 1 < ((2 : ℝ)^2)^n at hn
    rw [← pow_mul] at hn
    linarith
  have hp : 0 < ‖aeval w (localize a n A).D‖ := lt_of_le_of_lt (by positivity) hd
  refine ⟨norm_pos_iff.mp hp, (pi_norm_lt_iff hε).2 fun i => ?_⟩
  change ‖N w i / aeval w (localize a n A).D‖ < ε
  rw [norm_div, div_lt_iff₀ hp, mul_comm]
  exact lt_of_le_of_lt ((norm_le_pi_norm (N w) i).trans ((hM w hw).trans (le_abs_self M)))
    ((div_lt_iff₀ hε).mp hd)

/-- Damping leaves the small central part of the diameter essentially
unchanged. On the rest, the target vanishes and damping can only help. -/
private theorem damp_real {s : ℝ} {x y : ℂ} {n : ℕ} {ε : ℝ}
    (h : ‖x - y‖ < ε / 2) (hk : 1/2 ≤ |s| → y = 0)
    (ht : ‖y‖ * ((1/2 : ℝ)^2)^n < ε / 2) :
    ‖x / (1 + (s : ℂ)^(2*n)) - y‖ < ε := by
  have hd := real_denom s n
  have hp : 0 < ‖1 + (s : ℂ)^(2*n)‖ := zero_lt_one.trans_le hd
  have hε : 0 < ε := by linarith [norm_nonneg (x-y)]
  have hsmall : ‖y * (s : ℂ)^(2*n)‖ < ε / 2 := by
    rcases le_total (1/2) |s| with hs | hs
    · rw [hk hs, zero_mul, norm_zero]
      positivity
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [← pow_mul] at ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hs _) (norm_nonneg _)) ht
  rw [div_sub' (norm_pos_iff.mp hp), norm_div, div_lt_iff₀ hp]
  rw [show x - (1 + (s : ℂ)^(2*n)) * y = x - y - y * (s : ℂ)^(2*n) by ring]
  exact lt_of_le_of_lt (norm_sub_le _ _) (by nlinarith)

private theorem scaled_approx (dense : DenseRange (algebraMap E ℂ))
    (a : ℕ) (ha : 4 ≤ a) (f : ℝ → ℂ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : E[X], ∀ s ∈ Set.Icc (-2 : ℝ) 2,
      ‖((a : ℂ) + s)^2 * ((a : ℂ) + s - 1) * aeval ((a : ℂ) + s) p - f s‖ < ε := by
  let L (s : ℝ) := ((a : ℂ) + s)^2 * ((a : ℂ) + s - 1)
  have hL : Continuous L := by unfold L; fun_prop
  have hn (s : ℝ) (hs : s ∈ Set.Icc (-2 : ℝ) 2) : L s ≠ 0 := by
    have ha' : 4 ≤ (a : ℝ) := by exact_mod_cast ha
    have hs' : 1 < (a : ℝ) + s := by linarith [hs.1]
    have h₁ : (a : ℂ) + s ≠ 1 := by exact_mod_cast (ne_of_gt hs')
    have h₀ : (a : ℂ) + s ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans hs'))
    exact mul_ne_zero (pow_ne_zero _ h₀) (sub_ne_zero.mpr h₁)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hL.continuousOn
  obtain ⟨p, hp⟩ := interval_approx dense a (fun s => f s / L s)
    (hf.continuousOn.div hL.continuousOn hn) (ε / (|M| + 1)) (by positivity)
  refine ⟨p, fun s hs => ?_⟩
  have hb := hp s hs
  rw [Complex.ofReal_natCast] at hb
  change ‖L s * aeval ((a : ℂ) + s) p - f s‖ < ε
  rw [← mul_div_cancel₀ (f s) (hn s hs), ← mul_sub, norm_mul]
  have he := (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hb
  rw [mul_comm] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((hM s hs).trans ((le_abs_self M).trans (by linarith))) (norm_nonneg _)) he

/-- Construct an individual correction with uniform error on the selected
diameter and uniform smallness on a prescribed exterior compact set. -/
theorem exists_patch (dense : DenseRange (algebraMap E ℂ))
    (a : ℕ) (ha : 4 ≤ a) (f : ℝ → ι → ℂ) (hf : Continuous f)
    (hf₀ : ∀ s, 1/2 ≤ |s| → f s = 0)
    (S : Set ℂ) (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Patch E ι,
      (∀ w ∈ S, 2 ≤ ‖w - a‖ → aeval w Q.D ≠ 0 ∧ ‖Q.val w‖ < ε) ∧
      ∀ s ∈ Set.Icc (-2 : ℝ) 2, aeval ((a : ℂ) + s) Q.D ≠ 0 ∧
        ‖Q.val ((a : ℂ) + s) - f s‖ < ε := by
  choose A hA using fun i => scaled_approx dense a ha (fun s => f s i)
    ((continuous_apply i).comp hf) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  have ht : Tendsto (fun n : ℕ => M * ((1/2 : ℝ)^2)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)^2) (by norm_num)).const_mul M
  obtain ⟨n, hext, hn⟩ := ((Patch.outside a A S hS ε hε).and
    (ht.eventually_lt_const (half_pos hε))).exists
  refine ⟨Patch.localize a n A, hext, fun s hs => ?_⟩
  have he : aeval ((a : ℂ) + s) (Patch.localize a n A).D = 1 + (s : ℂ)^(2*n) := by
    rw [Patch.localize_eval, add_sub_cancel_left]
  refine ⟨he ▸ norm_pos_iff.mp (zero_lt_one.trans_le (real_denom s n)),
    (pi_norm_lt_iff hε).2 fun i => ?_⟩
  rw [Pi.sub_apply, Patch.val, he]
  apply damp_real (hA i s hs)
  · intro h
    rw [hf₀ s h]
    rfl
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((norm_le_pi_norm _ i).trans (hM s hs)) (by positivity)) hn

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
