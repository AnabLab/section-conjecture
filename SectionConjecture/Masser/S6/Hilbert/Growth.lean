import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Growth of functions that are eventually polynomial

For `f : ℕ → ℕ`, `growth f` is the least `d` with `f ν ≤ C (ν + 1)^d` for all `ν`. If `f`
agrees with a nonzero polynomial `P` for large `ν`, then `growth f = deg P`,
`f ν / ν^d → lc P`, and `d! · lc P` is a positive integer (finite differences).
-/

open Polynomial Filter Topology Finset

namespace SectionConjecture.Masser.Hilbert

noncomputable section

/-- The growth exponent of `f : ℕ → ℕ`. -/
def growth (f : ℕ → ℕ) : ℕ :=
  sInf {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ, (f ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}

lemma growth_le {f : ℕ → ℕ} {d : ℕ} {C : ℝ} (h : ∀ ν : ℕ, (f ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d) :
    growth f ≤ d :=
  Nat.sInf_le ⟨C, h⟩

/-- A real polynomial is bounded by `A (x + 1)^deg` on `x ≥ 0`. -/
lemma exists_abs_eval_le (Q : ℝ[X]) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → |Q.eval x| ≤ A * (x + 1) ^ Q.natDegree := by
  refine ⟨∑ i ∈ range (Q.natDegree + 1), |Q.coeff i|,
    Finset.sum_nonneg fun i _ => abs_nonneg _, fun x hx => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc x ^ i ≤ (x + 1) ^ i := pow_le_pow_left₀ hx (by linarith) i
    _ ≤ (x + 1) ^ Q.natDegree :=
      pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- If `f` is eventually bounded by a polynomial of degree `≤ e`, then `growth f ≤ e`. -/
lemma exists_bound_of_eventually_le {f : ℕ → ℕ} {Q : ℝ[X]} {N e : ℕ} (he : Q.natDegree ≤ e)
    (h : ∀ ν ≥ N, (f ν : ℝ) ≤ Q.eval (ν : ℝ)) :
    ∃ C : ℝ, ∀ ν : ℕ, (f ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ e := by
  obtain ⟨A, hA, hAQ⟩ := exists_abs_eval_le Q
  refine ⟨A + ∑ ν ∈ range N, (f ν : ℝ), fun ν => ?_⟩
  have hS : 0 ≤ ∑ ν ∈ range N, (f ν : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ ((ν : ℝ) + 1) ^ e := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ν])
  rcases lt_or_ge ν N with hν | hν
  · have : (f ν : ℝ) ≤ ∑ ν ∈ range N, (f ν : ℝ) :=
      Finset.single_le_sum (f := fun ν => (f ν : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr hν)
    nlinarith
  · have h2 := (h ν hν).trans ((le_abs_self _).trans (hAQ ν (Nat.cast_nonneg _)))
    have h3 : ((ν : ℝ) + 1) ^ Q.natDegree ≤ ((ν : ℝ) + 1) ^ e :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) ν]) he
    nlinarith [mul_le_mul_of_nonneg_left h3 hA]

lemma growth_le_of_eventually_le {f : ℕ → ℕ} {Q : ℝ[X]} {N e : ℕ} (he : Q.natDegree ≤ e)
    (h : ∀ ν ≥ N, (f ν : ℝ) ≤ Q.eval (ν : ℝ)) : growth f ≤ e :=
  let ⟨_, hC⟩ := exists_bound_of_eventually_le he h
  growth_le hC

variable {f : ℕ → ℕ} {P : ℚ[X]} {N : ℕ}

lemma eval_map_real (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) {ν : ℕ} (hν : N ≤ ν) :
    (f ν : ℝ) = (P.map (algebraMap ℚ ℝ)).eval (ν : ℝ) := by
  rw [eval_natCast_map, ← hP ν hν]
  simp

lemma growth_le_natDegree (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) :
    growth f ≤ P.natDegree :=
  growth_le_of_eventually_le (Q := P.map (algebraMap ℚ ℝ)) (N := N)
    (natDegree_map _).le fun _ hν => (eval_map_real hP hν).le

lemma tendsto_div_pow (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) :
    Tendsto (fun ν : ℕ => (f ν : ℝ) / (ν : ℝ) ^ P.natDegree) atTop
      (𝓝 (P.leadingCoeff : ℝ)) := by
  by_cases hP0 : P = 0
  · subst hP0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with ν hν
    have := hP ν hν
    simp only [eval_zero, Nat.cast_eq_zero] at this
    simp [this]
  set Q := P.map (algebraMap ℚ ℝ)
  have hdeg : Q.degree = ((X : ℝ[X]) ^ P.natDegree).degree := by
    rw [degree_X_pow, degree_map, degree_eq_natDegree hP0]
  have h1 := (Q.div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ hdeg).comp
    tendsto_natCast_atTop_atTop
  rw [leadingCoeff_X_pow, div_one, leadingCoeff_map] at h1
  refine (h1.congr' ?_).trans (le_of_eq (by simp))
  filter_upwards [eventually_ge_atTop N] with ν hν
  simp only [Function.comp_apply, eval_pow, eval_X]
  rw [eval_map_real hP hν]

lemma leadingCoeff_nonneg (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) :
    0 ≤ P.leadingCoeff := by
  have := ge_of_tendsto' (tendsto_div_pow hP) fun ν => by positivity
  exact_mod_cast this

lemma leadingCoeff_pos (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) (hP0 : P ≠ 0) :
    0 < P.leadingCoeff :=
  (leadingCoeff_nonneg hP).lt_of_ne (fun h => hP0 (leadingCoeff_eq_zero.mp h.symm))

theorem growth_eq_natDegree (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) (hP0 : P ≠ 0) :
    growth f = P.natDegree := by
  refine (growth_le_natDegree hP).antisymm ?_
  refine le_csInf ⟨_, Nat.sInf_mem (s := {d : ℕ | ∃ C : ℝ, ∀ ν : ℕ,
    (f ν : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d}) ⟨P.natDegree, ?_⟩⟩ ?_
  · exact exists_bound_of_eventually_le (Q := P.map (algebraMap ℚ ℝ)) (N := N)
      (natDegree_map _).le fun ν hν => (eval_map_real hP hν).le
  rintro e ⟨C, hC⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  set R : ℝ[X] := Polynomial.C C * (X + 1) ^ e
  have hRdeg : R.degree < ((X : ℝ[X]) ^ P.natDegree).degree := by
    rw [degree_X_pow]
    refine (degree_le_of_natDegree_le (natDegree_C_mul_le _ _ |>.trans
      (natDegree_pow_le.trans ?_))).trans_lt (by exact_mod_cast hlt)
    rw [show (X + 1 : ℝ[X]) = X + Polynomial.C 1 by simp, natDegree_X_add_C, mul_one]
  have h0 := (R.div_tendsto_atTop_zero_of_degree_lt _ hRdeg).comp tendsto_natCast_atTop_atTop
  have hle : (P.leadingCoeff : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_div_pow hP) h0 ?_
    filter_upwards [eventually_ge_atTop 1] with ν hν
    simp only [Function.comp_apply, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, R]
    have : (0 : ℝ) < (ν : ℝ) ^ P.natDegree := by
      have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
      positivity
    exact div_le_div_of_nonneg_right (hC ν) this.le
  have := leadingCoeff_pos hP hP0
  have : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast this
  linarith

/-- `d! · lc P` is an integer, by finite differences. -/
theorem exists_int_factorial_mul_leadingCoeff (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) :
    ∃ m : ℤ, (P.natDegree.factorial : ℚ) * P.leadingCoeff = m := by
  have h := congrFun P.fwdDiff_iter_degree_eq_factorial (N : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  refine ⟨∑ k ∈ range (P.natDegree + 1),
    (-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k * f (N + k), ?_⟩
  rw [mul_comm]
  have h' : P.leadingCoeff * (P.natDegree.factorial : ℚ) =
      ∑ k ∈ range (P.natDegree + 1),
        ((-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k) • P.eval ((N : ℚ) + k • 1) := by
    rw [h]; simp
  rw [h']
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hP (N + k) (by omega), zsmul_eq_mul]
  push_cast
  simp

/-- `d! · lc P` is a positive integer. -/
theorem exists_nat_factorial_mul_leadingCoeff (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ))
    (hP0 : P ≠ 0) : ∃ n : ℕ, 0 < n ∧ (P.natDegree.factorial : ℚ) * P.leadingCoeff = n := by
  obtain ⟨m, hm⟩ := exists_int_factorial_mul_leadingCoeff hP
  have hpos : (0 : ℚ) < P.natDegree.factorial * P.leadingCoeff :=
    mul_pos (by exact_mod_cast P.natDegree.factorial_pos) (leadingCoeff_pos hP hP0)
  rw [hm] at hpos
  have hm0 : 0 < m := by exact_mod_cast hpos
  refine ⟨m.toNat, by omega, ?_⟩
  rw [hm]
  exact_mod_cast (Int.toNat_of_nonneg hm0.le).symm

/-- Comparison of degrees: if `f ≤ c g` then `deg P_f ≤ deg P_g`. -/
lemma natDegree_le_of_le {g : ℕ → ℕ} {Q : ℚ[X]} {M : ℕ} {c : ℝ}
    (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) (hP0 : P ≠ 0)
    (hQ : ∀ ν ≥ M, (g ν : ℚ) = Q.eval (ν : ℚ)) (h : ∀ ν, (f ν : ℝ) ≤ c * g ν) :
    P.natDegree ≤ Q.natDegree := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpow : Tendsto (fun ν : ℕ => ((ν : ℝ) ^ (P.natDegree - Q.natDegree))⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2 := ((tendsto_div_pow hQ).const_mul c).mul hpow
  rw [mul_zero] at h2
  have hle : (P.leadingCoeff : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_div_pow hP) h2 ?_
    filter_upwards [eventually_ge_atTop 1] with ν hν
    have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
    have hsplit : (ν : ℝ) ^ P.natDegree =
        (ν : ℝ) ^ Q.natDegree * (ν : ℝ) ^ (P.natDegree - Q.natDegree) := by
      rw [← pow_add]; congr 1; omega
    have hA : (0 : ℝ) < (ν : ℝ) ^ Q.natDegree := by positivity
    have hB : (0 : ℝ) < (ν : ℝ) ^ (P.natDegree - Q.natDegree) := by positivity
    rw [hsplit]
    calc (f ν : ℝ) / ((ν : ℝ) ^ Q.natDegree * (ν : ℝ) ^ (P.natDegree - Q.natDegree))
        ≤ (c * g ν) / ((ν : ℝ) ^ Q.natDegree * (ν : ℝ) ^ (P.natDegree - Q.natDegree)) :=
          div_le_div_of_nonneg_right (h ν) (by positivity)
      _ = _ := by field_simp
  have := leadingCoeff_pos hP hP0
  have : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast this
  linarith

/-- Comparison of leading coefficients in equal degree. -/
lemma leadingCoeff_le_of_le {g : ℕ → ℕ} {Q : ℚ[X]} {M K : ℕ} {c : ℝ}
    (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) (hQ : ∀ ν ≥ M, (g ν : ℚ) = Q.eval (ν : ℚ))
    (hdeg : P.natDegree = Q.natDegree) (h : ∀ ν ≥ K, (f ν : ℝ) ≤ c * g ν) :
    (P.leadingCoeff : ℝ) ≤ c * Q.leadingCoeff := by
  have h2 := (tendsto_div_pow hQ).const_mul c
  rw [← hdeg] at h2
  refine le_of_tendsto_of_tendsto (tendsto_div_pow hP) h2
    (Filter.eventually_atTop.mpr ⟨K, fun ν hν => ?_⟩)
  dsimp only
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h ν hν) (by positivity)

/-- If `f ≥ 1` everywhere and `f` is eventually `P`, then `P ≠ 0`. -/
lemma ne_zero_of_one_le (hP : ∀ ν ≥ N, (f ν : ℚ) = P.eval (ν : ℚ)) (h1 : ∀ ν, 1 ≤ f ν) :
    P ≠ 0 := by
  rintro rfl
  have := hP N le_rfl
  simp only [eval_zero, Nat.cast_eq_zero] at this
  have := h1 N
  omega

end

end SectionConjecture.Masser.Hilbert
