import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Algebra.Rat

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- The weighted logarithmic derivative can be cleared in the entire
rectangle, including its corner where the weight is zero. -/
theorem adjoint_weight {A : Type} [CommRing A] [Algebra ℚ A]
    (P : MvPolynomial (Fin 2) A) (hP : IsUnit (constantCoeff P))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Q : MvPolynomial (Fin 2) A, Q.totalDegree < a + b ∧
      ∀ m ∈ ((b : MvPolynomial (Fin 2) A) * X 0 * pderiv 0 P -
        (a : MvPolynomial (Fin 2) A) * X 1 * pderiv 1 P - P * Q).support,
        a < m 0 ∨ b < m 1 := by
  -- The weighted Euler derivation `D = b u ∂ᵤ - a v ∂ᵥ`.
  obtain ⟨D, hD⟩ : ∃ D : Derivation A (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A),
      ∀ f, D f = (b : MvPolynomial (Fin 2) A) * X 0 * pderiv 0 f -
        (a : MvPolynomial (Fin 2) A) * X 1 * pderiv 1 f :=
    ⟨((b : MvPolynomial (Fin 2) A) * X 0) • pderiv 0 -
        ((a : MvPolynomial (Fin 2) A) * X 1) • pderiv 1,
      fun f => by rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply,
        smul_eq_mul, smul_eq_mul]⟩
  -- `X i * pderiv i` multiplies the coefficient of `m` by `m i`.
  have hXp : ∀ (i : Fin 2) (f : MvPolynomial (Fin 2) A) (m : Fin 2 →₀ ℕ),
      (X i * pderiv i f).coeff m = (m i : A) * f.coeff m := by
    intro i f m
    induction f using MvPolynomial.induction_on' with
    | monomial s r =>
      rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
      split_ifs with hs
      · rw [hs, nsmul_eq_mul]
      · rw [smul_zero, mul_zero]
    | add p q hp hq =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  -- So `D` multiplies the coefficient of `m` by `b m₀ - a m₁`.
  have hcD : ∀ (f : MvPolynomial (Fin 2) A) (m : Fin 2 →₀ ℕ),
      (D f).coeff m = ((b : A) * (m 0 : A) - (a : A) * (m 1 : A)) * f.coeff m := by
    intro f m
    rw [hD, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_assoc, mul_assoc,
      ← map_natCast (C : A →+* MvPolynomial (Fin 2) A) b,
      ← map_natCast (C : A →+* MvPolynomial (Fin 2) A) a, coeff_C_mul, coeff_C_mul, hXp, hXp]
    ring
  -- A coefficient of a product vanishes when every splitting has a vanishing factor.
  have hmul : ∀ (f g : MvPolynomial (Fin 2) A) (m : Fin 2 →₀ ℕ),
      (∀ p q : Fin 2 →₀ ℕ, p + q = m → f.coeff p = 0 ∨ g.coeff q = 0) →
        (f * g).coeff m = 0 := by
    intro f g m H
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases H x.1 x.2 (Finset.mem_antidiagonal.mp hx) with h | h <;> simp [h]
  -- Orders of vanishing at the origin add up under multiplication.
  have hW : ∀ (k l : ℕ) (f g : MvPolynomial (Fin 2) A),
      (∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < k → f.coeff m = 0) →
      (∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < l → g.coeff m = 0) →
      ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < k + l → (f * g).coeff m = 0 := by
    intro k l f g hf hg m hm
    refine hmul f g m fun p q hpq => ?_
    have h0 : p 0 + q 0 = m 0 := by rw [← hpq, Finsupp.add_apply]
    have h1 : p 1 + q 1 = m 1 := by rw [← hpq, Finsupp.add_apply]
    by_cases hp : p 0 + p 1 < k
    · exact Or.inl (hf p hp)
    · exact Or.inr (hg q (by omega))
  -- Normalize: `h = 1 - u P` has zero constant term.
  obtain ⟨u, hu⟩ := hP.exists_left_inv
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin 2) A, h = 1 - C u * P := ⟨_, rfl⟩
  have hh1 : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 1 → h.coeff m = 0 := by
    intro m hm
    have hm0 : m = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
    rw [hm0, hh, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_one_zero,
      coeff_C_mul, ← constantCoeff_eq, hu, sub_self]
  have hpow : ∀ k : ℕ, ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < k → (h ^ k).coeff m = 0 := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih => rw [pow_succ]; exact hW k 1 _ _ ih hh1
  have hDP : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 < 1 → (D P).coeff m = 0 := by
    intro m hm
    rw [hcD, show m 0 = 0 by omega, show m 1 = 0 by omega]
    simp
  have hDh : D h = -(C u * D P) := by
    rw [hh, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, derivation_C, smul_zero,
      add_zero, smul_eq_mul, zero_sub]
  -- The truncated logarithm `T = ∑ hⁱ⁺¹ / (i + 1)`, with `D T = (∑ hⁱ) D h`.
  have hr : ∀ i : ℕ, algebraMap ℚ A ((i : ℚ) + 1)⁻¹ * ((i + 1 : ℕ) : A) = 1 := by
    intro i
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, Nat.cast_add_one,
      inv_mul_cancel₀ (by positivity), map_one]
  obtain ⟨T, hDT⟩ : ∃ T : MvPolynomial (Fin 2) A,
      D T = (∑ i ∈ Finset.range (a + b), h ^ i) * D h := by
    refine ⟨∑ i ∈ Finset.range (a + b), C (algebraMap ℚ A ((i : ℚ) + 1)⁻¹) * h ^ (i + 1), ?_⟩
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, Derivation.leibniz_pow,
      Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, ← map_natCast C (i + 1),
      ← mul_assoc, ← map_mul, hr, map_one, one_mul]
  -- Truncate `-D T` below total degree `a + b`.
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin 2) A, ∀ m : Fin 2 →₀ ℕ,
      G.coeff m = if m 0 + m 1 < a + b then -(D T).coeff m else 0 := by
    refine ⟨∑ x ∈ (D T).support.filter (fun x => x 0 + x 1 < a + b),
      monomial x (-(D T).coeff x), fun m => ?_⟩
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter, mem_support_iff]
    by_cases hm : m 0 + m 1 < a + b <;> by_cases hc : (D T).coeff m = 0 <;> simp [hm, hc]
  -- The finite geometric series.
  have geom : ∀ k : ℕ, (1 - h) * ∑ i ∈ Finset.range k, h ^ i = 1 - h ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  refine ⟨G, ?_, ?_⟩
  · rw [totalDegree, Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
    intro s hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    by_contra hcon
    rw [mem_support_iff, hG] at hs
    simp [hcon] at hs
  · -- `D P - P G = D P hⁿ - P (G + D T)`; both terms vanish on the rectangle.
    have hE : (b : MvPolynomial (Fin 2) A) * X 0 * pderiv 0 P -
        (a : MvPolynomial (Fin 2) A) * X 1 * pderiv 1 P - P * G =
        D P * h ^ (a + b) - P * (G + D T) := by
      have e1 : C u * P = 1 - h := by rw [hh]; ring
      have key : P * ((∑ i ∈ Finset.range (a + b), h ^ i) * -(C u * D P)) =
          -(D P * (1 - h ^ (a + b))) := by
        rw [← geom (a + b), ← e1]; ring
      rw [← hD, hDT, hDh, mul_add, key]; ring
    rw [hE]
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hcon
    push Not at hcon
    apply hm
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      hW 1 (a + b) _ _ hDP (hpow _) m (by omega), zero_sub, neg_eq_zero]
    refine hmul P _ m fun p q hpq => Or.inr ?_
    have h0 : p 0 + q 0 = m 0 := by rw [← hpq, Finsupp.add_apply]
    have h1 : p 1 + q 1 = m 1 := by rw [← hpq, Finsupp.add_apply]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hG]
    split_ifs with hq
    · exact neg_add_cancel _
    · rw [zero_add, hcD, show q 0 = a by omega, show q 1 = b by omega, mul_comm (b : A),
        sub_self, zero_mul]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
