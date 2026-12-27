import SectionConjecture.Standard.CyclotomicClassNumber.ClassNumberBound

/-!
# The class numbers of the cyclotomic fields `ℚ(ζ_{pⁿ})` are unbounded

**Standard result.** For every prime `p`, the class number of `ℚ(ζ_{pⁿ})` tends to infinity
with `n`. This is a special case of the Brauer–Siegel theorem; see L. C. Washington,
*Introduction to Cyclotomic Fields*, Theorem 4.20 and §4.3, and T. Estermann's proof of the
lower bound for the residue used here.

The proof: write `K = ℚ(ζ_{p^(k+1)})`, `K⁺` its maximal real subfield and `N = [K : ℚ]`.
* `h_K ≥ κ_K |d_K| ^ (1/4) / ((2π) ^ (N/2) κ_{K⁺})` (CM class number formulas,
  `classNumber_ge`), with `|d_K| ≥ p ^ (N k)`;
* `κ_{K⁺} ≤ (2 (1 + log p ^ (k + 1))) ^ (N/2)`, from the factorization of `ζ_{K⁺}` into
  Dirichlet L-functions (`residue_maximalRealSubfield_le`);
* `κ_K ≥ c · (48 C (28 p ^ (k + 1)) ^ N) ^ (-1/8)` by Estermann's argument
  (`residue_ge`), given a point `σ ∈ [99/100, 1)`, independent of `k`, where
  `Re ((s - 1) ζ_K(s))` is nonnegative. Such a `σ` exists: either some `(s - 1) ζ_K(s)` vanishes
  at a point `β ∈ [99/100, 1)`, and then so do all the later ones (a zero of an L-function of
  conductor dividing `p ^ (k + 1)` stays a zero at all higher levels), or none does, and then
  `σ = 99/100` works by the intermediate value theorem.
These combine to a bound that tends to infinity (`growth`).
-/

open NumberField Complex Metric

namespace SectionConjecture.Standard

open CyclotomicClassNumber

/-- `p ^ (k + 1) > 2` for `k ≥ 1`. -/
lemma two_lt_pow_succ {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) : 2 < p ^ (k + 1) :=
  calc 2 < 2 ^ (k + 1) := by
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.out.two_le _

/-- `φ(p ^ (k + 1)) ≥ 2k`. -/
lemma two_mul_le_totient {p k : ℕ} [hp : Fact p.Prime] : 2 * k ≤ (p ^ (k + 1)).totient := by
  rw [Nat.totient_prime_pow hp.out k.succ_pos, Nat.succ_sub_one]
  have h1 : 2 * k ≤ 2 ^ k := by
    rcases k with _ | k
    · simp
    · have : k < 2 ^ k := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.out.two_le k
  have h3 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  nlinarith

/-- **The class numbers of `ℚ(ζ_{p^(k+1)})` tend to infinity.** -/
theorem exists_forall_lt_classNumber_cyclotomic (p : ℕ) [hp : Fact p.Prime] (B : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, B < classNumber (CyclotomicField (p ^ (k + 1)) ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcyc : ∀ k : ℕ, IsCyclotomicExtension {p ^ (k + 1)} ℚ (CyclotomicField (p ^ (k + 1)) ℚ) :=
    fun k => CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
  obtain ⟨C, hC1, hC⟩ := exists_bound_LFunctionTrivChar₁ (p := p)
  choose m a hm ha heq using fun j : ℕ =>
    @exists_cycPhi p hp (j + 2) (CyclotomicField (p ^ (j + 2 + 1)) ℚ) _ _ (hcyc (j + 2)) (by omega)
  -- choice of `σ`
  have hpos : ∀ {σ : ℝ}, 99 / 100 ≤ σ → 0 < (σ : ℂ).re := fun hσ => by
    rw [Complex.ofReal_re]; linarith
  have hκ : ∀ j, cycPhi p (j + 2) (a j) 1 =
      dedekindZeta_residue (CyclotomicField (p ^ (j + 2 + 1)) ℚ) := fun j =>
    @cycPhi_one p hp (j + 2) _ _ _ _ _ (ha j) (heq j)
  have hsel : ∃ σ : ℝ, 99 / 100 ≤ σ ∧ σ < 1 ∧
      ∃ j₁ : ℕ, ∀ j ≥ j₁, 0 ≤ (cycPhi p (j + 2) (a j) σ).re := by
    by_cases hA : ∃ j₀ : ℕ, ∃ β : ℝ, 99 / 100 ≤ β ∧ β < 1 ∧ cycPhi p (j₀ + 2) (a j₀) β = 0
    · obtain ⟨j₀, β, hβ1, hβ2, hβ⟩ := hA
      refine ⟨β, hβ1, hβ2, j₀, fun j hj => ?_⟩
      rw [cycPhi_eq_zero_of_le (by omega : j₀ + 2 ≤ j + 2) (ha j₀) (ha j) (hpos hβ1) hβ]
      simp
    · push Not at hA
      refine ⟨99 / 100, le_rfl, by norm_num, 0, fun j _ => ?_⟩
      by_contra hneg
      push Not at hneg
      set F := CyclotomicField (p ^ (j + 2 + 1)) ℚ
      have hdiff : DifferentiableOn ℂ (cycPhi p (j + 2) (a j)) {s | 0 < s.re} :=
        differentiableOn_cycPhi (ha j)
      have hcont : ContinuousOn (fun t : ℝ => (cycPhi p (j + 2) (a j) t).re)
          (Set.Icc (99 / 100) 1) := by
        refine Complex.continuous_re.comp_continuousOn ?_
        refine hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => ?_
        exact hpos ht.1
      have h1 : (cycPhi p (j + 2) (a j) ((1 : ℝ) : ℂ)).re = dedekindZeta_residue F := by
        rw [Complex.ofReal_one, hκ j, Complex.ofReal_re]
      have hκpos := dedekindZeta_residue_pos F
      obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc (by norm_num) hcont
        ⟨hneg.le, by rw [h1]; exact hκpos.le⟩
      have hβ1 : β ≠ 1 := by
        rintro rfl
        dsimp only at hβ0
        rw [h1] at hβ0
        exact hκpos.ne' hβ0
      have him : (cycPhi p (j + 2) (a j) β).im = 0 :=
        im_eq_zero_of_mem_Ioo (f := fun n ↦ (TauCeti.dedekindZetaCoeff F n : ℝ))
          (κ := dedekindZeta_residue F)
          (fun s hs => LSeriesSummable_dedekindZetaCoeff F hs)
          (hdiff.mono ball_subset_re_pos)
          (fun s hs => by
            simp only [F, heq j s hs, TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
              Complex.ofReal_natCast]) (hκ j)
          (by linarith [hβ.1]) (by linarith [hβ.2])
      dsimp only at hβ0
      exact hA j β hβ.1 (lt_of_le_of_ne hβ.2 hβ1) (Complex.ext hβ0 him)
  obtain ⟨σ, hσ1, hσ2, j₁, hj₁⟩ := hsel
  have hA0 : 0 < 1 / (1 - σ) := one_div_pos.mpr (by linarith)
  obtain ⟨k₀, hk₀⟩ := growth (P := (p : ℝ)) (by exact_mod_cast hp.out.two_le) hC1 hA0 (B : ℝ)
  refine ⟨max (j₁ + 2) k₀, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hj : j₁ ≤ j := by omega
  set F := CyclotomicField (p ^ (j + 2 + 1)) ℚ
  have : IsCyclotomicExtension {p ^ (j + 2 + 1)} ℚ F := hcyc (j + 2)
  have : IsCMField F := IsCyclotomicExtension.Rat.isCMField F (S := {p ^ (j + 2 + 1)})
    ⟨p ^ (j + 2 + 1), rfl, two_lt_pow_succ (by omega)⟩
  set n := Module.finrank ℚ (maximalRealSubfield F)
  have hN : (p ^ (j + 2 + 1)).totient = 2 * n := by
    rw [← IsCyclotomicExtension.Rat.finrank (p ^ (j + 2 + 1)) F]
    exact finrank_eq_two_mul_finrank_maximalRealSubfield F
  have hn : j + 2 ≤ n := by
    have := two_mul_le_totient (p := p) (k := j + 2)
    omega
  have hκ := residue_ge (ha j) (hm j) (heq j) hC1 (hC (j + 2)) hσ1 hσ2 (hj₁ j hj)
  have hh := classNumber_ge p (j + 2) F (by omega)
  have hg := hk₀ (j + 2) (le_of_max_le_right hk) n hn
  rw [hN] at hκ hh
  push_cast at hκ hh
  have hD : 0 < (2 * Real.pi) ^ n * (2 * (1 + Real.log ((p : ℝ) ^ (j + 2 + 1)))) ^ n := by
    have : 0 ≤ Real.log ((p : ℝ) ^ (j + 2 + 1)) :=
      Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hp.out.one_le))
    positivity
  have hY : 0 ≤ (((p : ℝ) ^ (2 * n * (j + 2))) ^ (1 / 4 : ℝ)) := by positivity
  have : (B : ℝ) < classNumber F := by
    refine hg.trans_le (le_trans ?_ hh)
    gcongr
  exact_mod_cast this

/-- **The class numbers of `ℚ(ζ_{pⁿ})` are unbounded**, along every tail of exponents. -/
theorem exists_le_lt_classNumber_cyclotomic (p : ℕ) [hp : Fact p.Prime] (B N₀ : ℕ) :
    ∃ n ≥ N₀, ∃ _ : NumberField (CyclotomicField (p ^ n) ℚ),
      B < NumberField.classNumber (CyclotomicField (p ^ n) ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨k₀, hk₀⟩ := exists_forall_lt_classNumber_cyclotomic p B
  exact ⟨max k₀ N₀ + 1, by omega, inferInstance, hk₀ _ (le_max_left _ _)⟩

/-- **The class numbers of `ℚ(ζ_{pⁿ})` are unbounded.** -/
theorem exists_lt_classNumber_cyclotomic (p : ℕ) [Fact p.Prime] (B : ℕ) :
    ∃ n : ℕ, ∃ _ : NumberField (CyclotomicField (p ^ n) ℚ),
      B < NumberField.classNumber (CyclotomicField (p ^ n) ℚ) :=
  let ⟨n, _, h⟩ := exists_le_lt_classNumber_cyclotomic p B 0
  ⟨n, h⟩

end SectionConjecture.Standard
