import SectionConjecture.LogBound.JointPlan.Centres.AmbientStability
import SectionConjecture.LogBound.JointPlan.Centres.LogChangePrice

/-!
# Shared polynomial multipliers in normalized logarithmic coordinates

Trrank 185–196. In the normalized log chart a monomial is its value
at the selected centre times the same germ at the unit centre. Only
the value changes. A polynomial supported on stationary slots, such
as a time-only correction, has exactly zero variation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

variable {σ : Type}

/-- The jet after converting the ordinary polynomial back to the
normalized logarithmic displacement variables. -/
def logTaylor (n : ℕ) (τ : ℂˣ) (y : σ → ℂˣ) :
    MvPolynomial σ ℂ →ₐ[ℂ] Ambient.Space ℂ σ (n + 1) :=
  (logChange n τ (fun j => some (y j))).symm.toAlgHom.comp
    (Ambient.taylor (n + 1) (fun j => (y j).val))

theorem logTaylor_X (n : ℕ) (τ : ℂˣ) (y : σ → ℂˣ) (j : σ) :
    logTaylor n τ y (X j) = (y j).val •
      (jetExp n (τ.val • Ambient.delta ℂ σ (n + 1) j) + 1) := by
  change (logChange n τ (fun j => some (y j))).symm
      (aeval (R := ℂ) (Ambient.coord (n + 1) (fun j => (y j).val)) (X j)) = _
  rw [aeval_X, Ambient.coord, map_add, logChange_symm_delta, AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one, smul_add] <;> rfl

theorem logTaylor_stationary (n : ℕ) (τ : ℂˣ) {y z : σ → ℂˣ} (p : MvPolynomial σ ℂ)
    (same : ∀ j ∈ p.vars, y j = z j) :
    logTaylor n τ y p = logTaylor n τ z p := by
  classical
  have eq : (logTaylor n τ y ∘ X) ∘ (Subtype.val : p.vars → σ) =
      (logTaylor n τ z ∘ X) ∘ (Subtype.val : p.vars → σ) := by
    funext j
    simp only [Function.comp_apply, logTaylor_X, same j.val j.prop]
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  rw [aeval_unique (logTaylor n τ y), aeval_unique (logTaylor n τ z),
    ← hq, aeval_rename, aeval_rename, eq]

theorem logTaylor_monomial (n : ℕ) (τ : ℂˣ) (y : σ → ℂˣ) (m : σ →₀ ℕ) :
    logTaylor n τ y (monomial m 1) =
      aeval (fun j => (y j).val) (monomial m (1 : ℂ)) •
        logTaylor n τ (fun _ : σ => 1) (monomial m 1) := by
  suffices h : ∀ (k : ℕ) (s : σ →₀ ℕ), s.degree = k →
      logTaylor n τ y (monomial s 1) =
        aeval (fun j => (y j).val) (monomial s (1 : ℂ)) •
          logTaylor n τ (fun _ : σ => 1) (monomial s 1) from h _ m rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [(Finsupp.degree_eq_zero_iff s).mp hs, monomial_zero', C_1, map_one, map_one, map_one,
      one_smul]
  | succ k ih =>
    intro s hs
    obtain ⟨j, hj⟩ : s.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at hs
    have le : Finsupp.single j 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have split : s = (s - Finsupp.single j 1) + Finsupp.single j 1 :=
      (tsub_add_cancel_of_le le).symm
    have deg : (s - Finsupp.single j 1).degree = k := by
      rw [split, map_add, Finsupp.degree_single] at hs
      omega
    rw [split, monomial_add_single, pow_one, map_mul, map_mul, map_mul, ih _ deg,
      aeval_X, logTaylor_X, logTaylor_X, Units.val_one, one_smul,
      smul_mul_assoc, mul_smul_comm, mul_smul]

private theorem constant_taylor_aeval (n : ℕ) (c : σ → ℂ) (p : MvPolynomial σ ℂ) :
    jetCoeff σ (n + 1) (Ambient.taylor (n + 1) c p) ⟨0, by simp⟩ = aeval c p := by
  rw [← JetHeight.proj_shift, jetCoeff_proj]
  change constantCoeff (JetHeight.shift c p) = _
  calc
    _ = aeval (0 : σ → ℂ) (JetHeight.shift c p) := by rw [aeval_zero] <;> rfl
    _ = _ := by
      rw [JetHeight.shift, comp_aeval_apply]
      apply congrArg (fun f => aeval f p)
      funext j
      simp

variable [Finite σ] {τ : ℂˣ} {y z : σ → ℂˣ} {n : ℕ} {K T β δ : ℝ}

private theorem norm_logTaylor_one_le (hK : 1 ≤ K) (ht : unitBound K τ)
    (hT : 0 ≤ T) (price : logChangePrice σ n K ≤ T) (m : σ →₀ ℕ) :
    ‖jetCoeff σ (n + 1) (logTaylor n τ (fun _ : σ => 1) (monomial m 1))‖ ≤
      T * ((Fintype.card (Low σ (n + 1)) : ℝ) * 2) ^ m.degree := by
  have units : ∀ _ : σ, ∀ u : ℂˣ, some (1 : ℂˣ) = some u → unitBound K u := by
    intro _ u hu
    rw [← Option.some.inj hu]
    simpa only [unitBound, Units.val_one, inv_one, norm_one, and_self] using hK
  let g := (logChange n τ (fun _ : σ => some 1)).symm.toLinearMap
  have hg : ∀ x, JetBound 1 x → JetBound T (g x) :=
    fun _ hx => (logChange_bounds (n := n) (z := fun _ : σ => some 1) ht units hx).2.mono price
  refine (norm_jetCoeff_map_le hT g hg
    (Ambient.taylor (n + 1) (fun _ : σ => (1 : ℂ)) (monomial m 1))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (norm_jetCoeff_taylor_monomial_le (fun _ : σ => (1 : ℂ)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ => by norm_num) _ _ rfl) hT

/-- Separate the chart size from the coefficient mass. -/
def logTaylorRadius (σ : Type) [Finite σ] (n : ℕ) (β : ℝ) : ℝ :=
  (((Fintype.card (Low σ (n + 1)) : ℝ) + 1) * β) *
    (((Fintype.card (Low σ (n + 1)) : ℝ) + 1) * 2)

set_option maxHeartbeats 400000 in
theorem norm_logTaylor_sub_monomial_le (hK : 1 ≤ K) (ht : unitBound K τ)
    (hT : 0 ≤ T) (price : logChangePrice σ n K ≤ T) (hβ : 1 ≤ β)
    (hy : ∀ j, 1 + ‖(y j).val‖ ≤ β) (hz : ∀ j, 1 + ‖(z j).val‖ ≤ β)
    (hδ : 0 ≤ δ) (hd : ∀ j, ‖(y j).val - (z j).val‖ ≤ δ)
    {D : ℕ} (m : σ →₀ ℕ) (hm : m.degree ≤ D) :
    ‖jetCoeff σ (n + 1) (logTaylor n τ y (monomial m 1) - logTaylor n τ z (monomial m 1))‖ ≤
      D * δ * T * logTaylorRadius σ n β ^ D := by
  let L : ℝ := Fintype.card (Low σ (n + 1))
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hb := zero_le_one.trans hβ
  have eval : ‖aeval (fun j => (y j).val) (monomial m (1 : ℂ)) -
      aeval (fun j => (z j).val) (monomial m (1 : ℂ))‖ ≤ m.degree * δ * (L * β) ^ m.degree := by
    have h := (jetBound_iff _).mp (jetBound_of_norm_le
      (norm_jetCoeff_taylor_sub_monomial_le (n := n + 1) hβ hy hz hδ hd _ m rfl)) ⟨0, by simp⟩
    rw [map_sub, Pi.sub_apply, constant_taylor_aeval, constant_taylor_aeval] at h
    exact h
  rw [logTaylor_monomial n τ y, logTaylor_monomial n τ z, ← sub_smul, map_smul, norm_smul]
  refine (mul_le_mul eval (norm_logTaylor_one_le hK ht hT price m)
    (norm_nonneg _) (by positivity)).trans ?_
  have hr : 1 ≤ logTaylorRadius σ n β :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) hβ)
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))
  have cap : L * β * (L * 2) ≤ logTaylorRadius σ n β := by
    change L * β * (L * 2) ≤ (L + 1) * β * ((L + 1) * 2)
    gcongr <;> linarith
  calc
    _ = (m.degree : ℝ) * δ * T * (L * β * (L * 2)) ^ m.degree := by
      rw [mul_pow (L * β)]; dsimp only [L]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ) hT)
      ((pow_le_pow_left₀ (by positivity) cap _).trans (pow_le_pow_right₀ hr hm))
      (by positivity) (by positivity)

/-- Polynomial error in all prescribed coefficients at once. -/
theorem norm_logTaylor_sub_le (hK : 1 ≤ K) (ht : unitBound K τ)
    (hT : 0 ≤ T) (price : logChangePrice σ n K ≤ T) (hβ : 1 ≤ β)
    (hy : ∀ j, 1 + ‖(y j).val‖ ≤ β) (hz : ∀ j, 1 + ‖(z j).val‖ ≤ β)
    (hδ : 0 ≤ δ) (hd : ∀ j, ‖(y j).val - (z j).val‖ ≤ δ)
    {D : ℕ} (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ D) :
    ‖jetCoeff σ (n + 1) (logTaylor n τ y p - logTaylor n τ z p)‖ ≤
      Complexity.mass (NormedField.toAbsoluteValue ℂ) p *
        (D * δ * T * logTaylorRadius σ n β ^ D) := by
  have hs : p = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℂ) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact p.as_sum
  have eq : jetCoeff σ (n + 1) (logTaylor n τ y p - logTaylor n τ z p) =
      ∑ m ∈ p.support, p.coeff m • jetCoeff σ (n + 1)
        (logTaylor n τ y (monomial m 1) - logTaylor n τ z (monomial m 1)) := by
    conv_lhs => rw [hs]
    simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  have mass : Complexity.mass (NormedField.toAbsoluteValue ℂ) p =
      ∑ m ∈ p.support, ‖p.coeff m‖ := rfl
  rw [eq, mass, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left
    (norm_logTaylor_sub_monomial_le hK ht hT price hβ hy hz hδ hd m ?_) (norm_nonneg _)
  rw [Finsupp.degree_apply]
  exact (le_totalDegree hm).trans hp

/-- A shared multiplier incurs the logarithmic price of the coefficient
mass, the fixed chart conversion, and the degree times the log radius. -/
theorem jetBound_logTaylor_sub_exp {M B E : ℝ} {D : ℕ}
    (hK : 1 ≤ K) (ht : unitBound K τ) (hT : 0 ≤ T) (price : logChangePrice σ n K ≤ T)
    (hβ : 1 ≤ β) (hy : ∀ j, 1 + ‖(y j).val‖ ≤ β) (hz : ∀ j, 1 + ‖(z j).val‖ ≤ β)
    (hd : ∀ j, ‖(y j).val - (z j).val‖ ≤ Real.exp (-E))
    (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ D)
    (mass : Complexity.mass (NormedField.toAbsoluteValue ℂ) p * D * T ≤ Real.exp M)
    (radius : logTaylorRadius σ n β ≤ Real.exp B) :
    JetBound (Real.exp (-E + M + D * B)) (logTaylor n τ y p - logTaylor n τ z p) := by
  have hb := zero_le_one.trans hβ
  have hr : 0 ≤ logTaylorRadius σ n β := by unfold logTaylorRadius; positivity
  apply jetBound_of_norm_le
  refine (norm_logTaylor_sub_le hK ht hT price hβ hy hz (Real.exp_pos _).le hd p hp).trans ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
  calc
    _ = Real.exp (-E) * (Complexity.mass (NormedField.toAbsoluteValue ℂ) p * D * T) *
        logTaylorRadius σ n β ^ D := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le)
      (pow_le_pow_left₀ hr radius _) (by positivity) (by positivity)

/-- The same arbitrary stationary time polynomial may be added at both
centres, without a price for its coefficients. -/
theorem logTaylor_add_stationary_sub (n : ℕ) (τ : ℂˣ) {y z : σ → ℂˣ}
    (p q : MvPolynomial σ ℂ) (same : ∀ j ∈ q.vars, y j = z j) :
    logTaylor n τ y (p + q) - logTaylor n τ z (p + q) =
      logTaylor n τ y p - logTaylor n τ z p := by
  rw [map_add, map_add, logTaylor_stationary n τ q same, add_sub_add_right_eq_sub]

end SectionConjecture.LogBound.JointPlan.Centres
