import SectionConjecture.Masser.S8.Core.Arith

/-!
# S8a. The denominator form (Masser 1984, Lemma 11)

Masser needs a linear form `θ₀' = ∑ kᵢ θᵢ` with small integer coefficients that does not
vanish at the points `s v`, `0 ≤ s ≤ S`. We take `kᵢ = k^(e i)` for an injective
`e : σ → ℕ` and an integer `k`. At a point `w` of height `≤ c₀` with a coordinate `1`, the
value `∑ wᵢ k^(e i)` is a polynomial in `k` with algebraic coefficients. By the root bound
(`log_le_of_eval_eq_zero`) it is nonzero as soon as `k > 2 e^c₀`. At one further point
`w ≠ 0` (the origin) it has at most `|σ| - 1` roots, so one of `|σ|` consecutive values of
`k` works there as well. This replaces Gelfond's inequality (S2c).
-/

open OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

variable {σ : Type} [Fintype σ]

/-- The coefficient vector `(k^(e i))ᵢ`. -/
def kvec (e : σ → ℕ) (k : ℕ) : σ → ℤ := fun i => (k : ℤ) ^ e i

theorem lf_kvec (e : σ → ℕ) (k : ℕ) (w : σ → ℂ) :
    lf (kvec e k) w = ∑ i, w i * (k : ℂ) ^ e i := by
  simp only [lf, kvec]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

omit [Fintype σ] in
theorem abs_kvec_le (e : σ → ℕ) (k n : ℕ) (hk : 1 ≤ k) (he : ∀ i, e i ≤ n) (i : σ) :
    |((kvec e k i : ℤ) : ℝ)| ≤ (k : ℝ) ^ n := by
  simp only [kvec]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by exact_mod_cast hk) (he i)

/-- Lemma 11 at points of small height. -/
theorem lf_kvec_ne_zero {w : σ → ℂ} (hw : ∀ i, IsAlgebraic ℚ (w i)) {i₀ : σ} (h1 : w i₀ = 1)
    {e : σ → ℕ} (he : Function.Injective e) {c₀ : ℝ} (hh : projectiveHeight w ≤ c₀) {k : ℕ}
    (hk : 2 * exp c₀ < k) : lf (kvec e k) w ≠ 0 := by
  intro h
  rw [lf_kvec] at h
  have hb := log_le_of_eval_eq_zero hw h1 he h
  have hpos : 0 < 2 * exp c₀ := by positivity
  have h2 : log (2 * exp c₀) < log (max 1 (k : ℝ)) :=
    log_lt_log hpos (hk.trans_le (le_max_right _ _))
  rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at h2
  linarith

/-- Lemma 11 at one further point: among `|σ|` consecutive values one works. -/
theorem exists_lf_kvec_ne_zero {w : σ → ℂ} (hw : w ≠ 0) {e : σ → ℕ}
    (he : Function.Injective e) (heN : ∀ i, e i < Fintype.card σ) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ k ≤ K + Fintype.card σ ∧ lf (kvec e k) w ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  let p : Polynomial ℂ := ∑ i, Polynomial.C (w i) * Polynomial.X ^ e i
  have hcoeff : p.coeff (e i₀) = w i₀ := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by
      simp only [ite_eq_right_iff]; exact fun h => absurd (he h).symm hj) (by simp)]
    simp
  have hp0 : p ≠ 0 := fun h => hi₀ (by rw [← hcoeff, h, Polynomial.coeff_zero]; rfl)
  have hdeg : p.natDegree ≤ Fintype.card σ - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := heN i; omega)
  by_contra hcon
  push Not at hcon
  let Z : Finset ℂ := (Finset.Ioc K (K + Fintype.card σ)).image fun k : ℕ => (k : ℂ)
  have hZ : Z.val ⊆ p.roots := by
    intro z hz
    have hz' : z ∈ Z := hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    have h0 := hcon k hk1 hk2
    rw [lf_kvec] at h0
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simpa using h0
  have hcard : Z.card = Fintype.card σ := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ioc]
    omega
  have h := Polynomial.card_le_degree_of_subset_roots hZ
  have hσ : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  omega

end

end SectionConjecture.Masser.S8a
