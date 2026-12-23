import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# S2c. Heights of polynomials and of their values

* `height_eval_le` (Masser 1984, (3); Anderson–Masser, Lemma 1 p. 26):
  for `P ∈ ℤ[x]` of total degree `≤ D` and length `L(P) = ∑ |coefficients|`,
  `h(P(α)) ≤ log L(P) + D ∑ h(αᵢ)`.
* `polyHeight_add_le` (Masser 1984, (2); Gelfond's inequality, Gelfond,
  *Transcendental and algebraic numbers*, p. 135): for one-variable polynomials with
  algebraic coefficients, `h(P) + h(Q) ≤ h(PQ) + 2 (deg PQ + 1)`. Archimedean places by
  Mahler measure (`M(PQ) = M(P) M(Q)`, `H(P) ≤ 2^deg M(P)`, `M(P) ≤ √(deg+1) H(P)`),
  non-archimedean places by Gauss's lemma. Bombieri–Gubler, *Heights*, Thm 1.6.13.

Both are proved in the field `qbar` of algebraic numbers, place by place, with the
local cost machinery `Arith.Emb` (`mean`, `light`, `Budget`).
-/

namespace SectionConjecture.Masser

open OAI.NumberTheory.Transcendence

noncomputable section

/-- The absolute logarithmic height of a polynomial: of its coefficient vector. -/
def polyHeight (P : Polynomial ℂ) : ℝ :=
  Arith.projectiveHeight fun i : Fin (P.natDegree + 1) => P.coeff i

/-- The length `∑ |aₘ|` of an integer polynomial. -/
def length {ι : Type} (P : MvPolynomial ι ℤ) : ℝ := ∑ m ∈ P.support, |(P.coeff m : ℝ)|

namespace PolyHeight

open Arith Real

lemma length_nonneg {ι : Type} (P : MvPolynomial ι ℤ) : 0 ≤ log (length P) := by
  have : length P = ((∑ m ∈ P.support, (P.coeff m).natAbs : ℕ) : ℝ) := by
    simp [length, Nat.cast_natAbs]
  rw [this]
  exact log_natCast_nonneg _

/-- Local bound for the value of an integer polynomial. -/
lemma abv_aeval_le {ι : Type} [Fintype ι] {K : Type} [Field K] (v : Emb K)
    (P : MvPolynomial ι ℤ) (β : ι → K) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hβ : ∀ i, v.abv (β i) ≤ exp (l i)) :
    v.abv (MvPolynomial.aeval β P) ≤
      exp (v.arch (log (length P)) + P.totalDegree * ∑ i, l i) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  set E := exp (P.totalDegree * ∑ i, l i) with hE
  have hmono (m : ι →₀ ℕ) (hm : m ∈ P.support) : v.abv (∏ i, β i ^ m i) ≤ E := by
    refine (v.abv_prod_le (g := fun i => m i * l i) fun i _ => v.abv_pow_le (hβ i) _).trans ?_
    rw [hE, exp_le_exp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hl i)
    have h1 : m i ≤ m.sum fun _ e => e := by
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    exact_mod_cast h1.trans (MvPolynomial.le_totalDegree hm)
  have hE0 : 0 ≤ E := (exp_pos _).le
  unfold Emb.arch
  split
  · rename_i hv
    rw [exp_add, ← hE]
    refine (v.abv.sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, v.abv (algebraMap ℤ K (P.coeff m) * ∏ i, β i ^ m i)
        ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| * E := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [map_mul, eq_intCast, v.abv_intCast_of_base hv]
          exact mul_le_mul_of_nonneg_left (hmono m hm) (abs_nonneg _)
      _ = length P * E := by rw [length, Finset.sum_mul]
      _ ≤ exp (log (length P)) * E :=
          mul_le_mul_of_nonneg_right (le_exp_log _) hE0
  · rename_i hv
    rw [zero_add, ← hE]
    rcases P.support.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.sum_empty, map_zero]
      exact hE0
    refine ((v.isNonarchimedean hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ ?_)
    intro m hm
    rw [map_mul, eq_intCast]
    have h1 : v.abv (P.coeff m : K) ≤ 1 := (v.isNonarchimedean hv).apply_intCast_le_one
      (map_zero_le v.abv 1) (map_one v.abv) (map_neg_eq_map v.abv)
    calc v.abv (P.coeff m : K) * v.abv (∏ i, β i ^ m i) ≤ 1 * E :=
          mul_le_mul h1 (hmono m hm) (v.abv.nonneg _) zero_le_one
      _ = E := one_mul E


section Gelfond

open Polynomial

variable {K : Type} [Field K]

/-- The largest local absolute value of a coefficient of `R`. -/
def supAbv (v : Emb K) (R : K[X]) : ℝ := ⨆ i : Fin (R.natDegree + 1), v.abv (R.coeff i)

lemma iSup_fin_eq {d : ℕ} (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hfz : ∀ i, d < i → f i = 0)
    {s : ℝ} (hs : ∀ i, f i ≤ s) (hs' : ∃ i, s = f i) : ⨆ i : Fin (d + 1), f i = s := by
  refine le_antisymm (ciSup_le (f := fun i : Fin (d + 1) => f i) fun i => hs i) ?_
  obtain ⟨i, rfl⟩ := hs'
  by_cases hi : i ≤ d
  · exact le_ciSup (f := fun j : Fin (d + 1) => f j) (Set.finite_range _).bddAbove
      ⟨i, by omega⟩
  · rw [hfz i (by omega)]
    exact (hf0 0).trans (le_ciSup (f := fun j : Fin (d + 1) => f j)
      (Set.finite_range _).bddAbove ⟨0, by omega⟩)

lemma supAbv_eq_gaussNorm (v : Emb K) (R : K[X]) : supAbv v R = R.gaussNorm v.abv 1 := by
  refine iSup_fin_eq (fun i => v.abv (R.coeff i)) (fun i => v.abv.nonneg _)
    (fun i hi => by simp [coeff_eq_zero_of_natDegree_lt hi]) (fun i => ?_) ?_
  · simpa using le_gaussNorm v.abv R zero_le_one i
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm v.abv 1 R
    exact ⟨i, by simpa using hi⟩

lemma supAbv_eq_supNorm (σ : K →+* ℂ) (R : K[X]) :
    supAbv (⟨none, σ⟩ : Emb K) R = (R.map σ).supNorm := by
  have : supAbv (⟨none, σ⟩ : Emb K) R =
      ⨆ i : Fin (R.natDegree + 1), ‖(R.map σ).coeff i‖ := by
    simp only [supAbv, coeff_map, ← Emb.norm_hom]
  rw [this]
  refine iSup_fin_eq (fun i => ‖(R.map σ).coeff i‖) (fun i => norm_nonneg _)
    (fun i hi => by simp [coeff_map, coeff_eq_zero_of_natDegree_lt hi])
    (fun i => le_supNorm _ i) ?_
  obtain ⟨i, hi⟩ := exists_eq_supNorm (R.map σ)
  exact ⟨i, hi⟩

lemma supAbv_pos (v : Emb K) {R : K[X]} (hR : R ≠ 0) : 0 < supAbv v R :=
  (v.abv.pos (leadingCoeff_ne_zero.mpr hR)).trans_le
    (le_ciSup (f := fun j : Fin (R.natDegree + 1) => v.abv (R.coeff j))
      (Set.finite_range _).bddAbove ⟨R.natDegree, by omega⟩)

lemma two_pow_mul_sqrt_le (N : ℕ) :
    (2 : ℝ) ^ N * √((N : ℝ) + 1) ≤ exp (2 * ((N : ℝ) + 1)) := by
  have h2 : (2 : ℝ) ^ N ≤ exp N := by
    rw [← exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) N
  have hs : √((N : ℝ) + 1) ≤ exp N := by
    rw [Real.sqrt_le_iff]
    refine ⟨(exp_pos _).le, ?_⟩
    have h1 : (N : ℝ) + 1 ≤ exp N := add_one_le_exp _
    have h0 : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith
  calc (2 : ℝ) ^ N * √((N : ℝ) + 1) ≤ exp N * exp N :=
        mul_le_mul h2 hs (Real.sqrt_nonneg _) (exp_pos _).le
    _ = exp (2 * N) := by rw [← exp_add]; ring_nf
    _ ≤ exp (2 * ((N : ℝ) + 1)) := exp_le_exp.mpr (by linarith)

/-- Archimedean Gelfond inequality via the Mahler measure. -/
lemma supNorm_mul_le {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.supNorm * q.supNorm ≤ exp (2 * (((p * q).natDegree : ℝ) + 1)) * (p * q).supNorm := by
  have hb (r : ℂ[X]) : r.supNorm ≤ 2 ^ r.natDegree * r.mahlerMeasure :=
    (supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure r).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _)
        (mahlerMeasure_nonneg r))
  have hdeg : (p * q).natDegree = p.natDegree + q.natDegree := natDegree_mul hp hq
  calc p.supNorm * q.supNorm
      ≤ (2 ^ p.natDegree * p.mahlerMeasure) * (2 ^ q.natDegree * q.mahlerMeasure) :=
        mul_le_mul (hb p) (hb q) (supNorm_nonneg _)
          (mul_nonneg (by positivity) (mahlerMeasure_nonneg p))
    _ = 2 ^ (p * q).natDegree * (p * q).mahlerMeasure := by
        rw [mahlerMeasure_mul, hdeg, pow_add]; ring
    _ ≤ 2 ^ (p * q).natDegree * (√(((p * q).natDegree : ℝ) + 1) * (p * q).supNorm) :=
        mul_le_mul_of_nonneg_left (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _)
          (by positivity)
    _ = (2 ^ (p * q).natDegree * √(((p * q).natDegree : ℝ) + 1)) * (p * q).supNorm := by
        ring
    _ ≤ exp (2 * (((p * q).natDegree : ℝ) + 1)) * (p * q).supNorm :=
        mul_le_mul_of_nonneg_right (two_pow_mul_sqrt_le _) (supNorm_nonneg _)

lemma supAbv_mul_le (v : Emb K) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    supAbv v P * supAbv v Q ≤
      exp (v.arch (2 * (((P * Q).natDegree : ℝ) + 1))) * supAbv v (P * Q) := by
  rcases v with ⟨_ | p, σ⟩
  · simp only [Emb.arch, ↓reduceIte]
    rw [supAbv_eq_supNorm, supAbv_eq_supNorm, supAbv_eq_supNorm]
    have h := supNorm_mul_le ((Polynomial.map_ne_zero_iff σ.injective).mpr hP)
      ((Polynomial.map_ne_zero_iff σ.injective).mpr hQ)
    rwa [← Polynomial.map_mul, natDegree_map_eq_of_injective σ.injective] at h
  · have hna := Emb.isNonarchimedean (⟨some p, σ⟩ : Emb K) (Option.some_ne_none p)
    simp only [Emb.arch, reduceCtorEq, ↓reduceIte, exp_zero, one_mul]
    rw [supAbv_eq_gaussNorm, supAbv_eq_gaussNorm, supAbv_eq_gaussNorm,
      gaussNorm_mul hna zero_lt_one]

lemma logs_add_le (v : Emb K) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    v.logs (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        v.logs (fun i : Fin (Q.natDegree + 1) => Q.coeff i) ≤
      v.logs (fun i : Fin ((P * Q).natDegree + 1) => (P * Q).coeff i) +
        v.arch (2 * (((P * Q).natDegree : ℝ) + 1)) := by
  have hA := supAbv_pos v hP
  have hB := supAbv_pos v hQ
  have hC := supAbv_pos v (mul_ne_zero hP hQ)
  change log (supAbv v P) + log (supAbv v Q) ≤ log (supAbv v (P * Q)) + _
  calc log (supAbv v P) + log (supAbv v Q) = log (supAbv v P * supAbv v Q) :=
        (log_mul hA.ne' hB.ne').symm
    _ ≤ log (exp (v.arch (2 * (((P * Q).natDegree : ℝ) + 1))) * supAbv v (P * Q)) :=
        log_le_log (mul_pos hA hB) (supAbv_mul_le v hP hQ)
    _ = _ := by rw [log_mul (exp_pos _).ne' hC.ne', log_exp, add_comm]

lemma projectiveHeight_fin_congr {d e : ℕ} (h : d = e) (c : ℕ → ℂ) :
    projectiveHeight (fun i : Fin (d + 1) => c i) =
      projectiveHeight (fun i : Fin (e + 1) => c i) := by
  subst h; rfl

lemma polyHeight_map (R : qbar[X]) :
    polyHeight (R.map (algebraMap qbar ℂ)) =
      projectiveHeight (fun i : Fin (R.natDegree + 1) => R.coeff i) := by
  unfold polyHeight
  rw [projectiveHeight_fin_congr
    (natDegree_map_eq_of_injective (algebraMap qbar ℂ).injective R)]
  simp only [coeff_map]
  exact projectiveHeight_map (algebraMap qbar ℂ) _

lemma exists_lift {P : ℂ[X]} (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) :
    ∃ P' : qbar[X], P'.map (algebraMap qbar ℂ) = P := by
  have : P ∈ lifts (algebraMap qbar ℂ) :=
    (lifts_iff_coeff_lifts P).mpr fun n => ⟨⟨P.coeff n, (hP n).isIntegral⟩, rfl⟩
  exact (mem_lifts P).mp this

end Gelfond

end PolyHeight

open PolyHeight in
theorem height_eval_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (α : ι → ℂ)
    (hα : ∀ i, IsAlgebraic ℚ (α i)) :
    Arith.height (MvPolynomial.aeval α P) ≤
      Real.log (length P) + P.totalDegree * ∑ i, Arith.height (α i) := by
  let β : ι → qbar := fun i => ⟨α i, (hα i).isIntegral⟩
  let φ : qbar →ₐ[ℤ] ℂ := (algebraMap qbar ℂ).toIntAlgHom
  have hval : MvPolynomial.aeval α P = φ (MvPolynomial.aeval β P) := by
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hβ (i : ι) : Arith.height (α i) = Arith.height (β i) :=
    Arith.height_map (algebraMap qbar ℂ) (β i)
  rw [hval, show φ (MvPolynomial.aeval β P) = algebraMap qbar ℂ (MvPolynomial.aeval β P)
    from rfl, Arith.height_map]
  simp_rw [hβ]
  have hb := ((Arith.Emb.budget_arch (K := qbar) (length_nonneg P)).add
    ((Arith.Emb.Budget.sum (s := Finset.univ) (fun i _ =>
      Arith.Emb.budget_logsAff (K := qbar) (Set.finite_range fun _ : Unit => β i))).mul
      (Nat.cast_nonneg P.totalDegree)))
  refine hb.aff fun v _ => ?_
  exact abv_aeval_le v P β _ (fun i => v.logsAff_nonneg (Set.finite_range _))
    (fun i => v.abv_le_exp_logsAff (Set.finite_range fun _ : Unit => β i) ())

open PolyHeight in
theorem polyHeight_add_le (P Q : Polynomial ℂ) (hP : ∀ i, IsAlgebraic ℚ (P.coeff i))
    (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i)) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    polyHeight P + polyHeight Q ≤ polyHeight (P * Q) + 2 * ((P * Q).natDegree + 1) := by
  obtain ⟨P', rfl⟩ := exists_lift hP
  obtain ⟨Q', rfl⟩ := exists_lift hQ
  have hP' : P' ≠ 0 := by rintro rfl; exact hP0 (Polynomial.map_zero _)
  have hQ' : Q' ≠ 0 := by rintro rfl; exact hQ0 (Polynomial.map_zero _)
  rw [← Polynomial.map_mul, polyHeight_map, polyHeight_map, polyHeight_map,
    Polynomial.natDegree_map_eq_of_injective (algebraMap qbar ℂ).injective]
  rw [← Arith.Emb.mean_logs (Set.finite_range _), ← Arith.Emb.mean_logs (Set.finite_range _),
    ← Arith.Emb.mean_logs (Set.finite_range _), ← Arith.Emb.mean_add,
    ← Arith.Emb.mean_arch (K := qbar) (2 * (((P' * Q').natDegree : ℝ) + 1)),
    ← Arith.Emb.mean_add]
  exact Arith.Emb.mean_mono
    ((Arith.Emb.light_logs (Set.finite_range _)).add
      (Arith.Emb.light_logs (Set.finite_range _)))
    ((Arith.Emb.light_logs (Set.finite_range _)).add (Arith.Emb.light_arch _))
    fun v => logs_add_le v hP' hQ'

end

end SectionConjecture.Masser
