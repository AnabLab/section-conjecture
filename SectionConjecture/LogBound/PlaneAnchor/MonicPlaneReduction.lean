import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination

/-! # Filtered reduction modulo a plane equation monic in its ordinate

Write `x` and `y` for the variables `0` and `1`, and let `F = y ^ d + B` with `0 < d`, the
`y`-degree of `B` below `d` and the total degree of `B` at most `d`. Over an arbitrary commutative
ring we construct one linear map which sends every polynomial to its remainder modulo `F`, of
`y`-degree below `d`, without raising the total degree (C2.3 and C2.7 of the curve plan on issue
#2721).

* `MonicPlaneReduction.exists_remainder`: existence of the remainder. Replace every monomial
  `c x ^ i y ^ j` with `d ≤ j` by `-c x ^ i y ^ (j - d) B`; this lowers the bound on the `y`-degree
  and does not raise the total degree.
* `MonicPlaneReduction.eq_zero_of_dvd`: a multiple of `F` of `y`-degree below `d` vanishes.
* `monic_plane_reduction`: the resulting linear reduction, and its compatibility with the Jacobian
  operator `H ↦ H_x F_y - H_y F_x`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

namespace MonicPlaneReduction

variable {R : Type} [CommRing R] {d : ℕ} {B : MvPolynomial (Fin 2) R}

/-- The degree of a monomial in one variable is at most its exponent there. -/
theorem degreeOf_monomial_le (m : Fin 2 →₀ ℕ) (i : Fin 2) (c : R) :
    (monomial m c).degreeOf i ≤ m i := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (degreeOf_monomial_eq m i hc).le

/-- One reduction step for a monomial: if `d ≤ n` and its `y`-exponent is at most `n`, it is
congruent modulo `y ^ d + B` to a polynomial of `y`-degree below `n` and of no larger total
degree. -/
theorem exists_step (hy : B.degreeOf 1 < d) (hb : B.totalDegree ≤ d) {n : ℕ} (hn : d ≤ n)
    (m : Fin 2 →₀ ℕ) (hm : m 1 ≤ n) (c : R) :
    ∃ G : MvPolynomial (Fin 2) R, G.degreeOf 1 < n ∧
      G.totalDegree ≤ (m.sum fun _ e => e) ∧ X 1 ^ d + B ∣ monomial m c - G := by
  by_cases h : m 1 < d
  · refine ⟨monomial m c, ?_, totalDegree_monomial_le m c, by simp⟩
    exact (degreeOf_monomial_le m 1 c).trans_lt (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + Finsupp.single 1 d :=
      ⟨m - Finsupp.single 1 d, (tsub_add_cancel_of_le (by simpa using h)).symm⟩
    have hk : k 1 + d ≤ n := by simpa using hm
    refine ⟨-(monomial k c * B), ?_, ?_, monomial k c, ?_⟩
    · rw [degreeOf_neg]
      have h1 := degreeOf_mul_le 1 (monomial k c) B
      have h2 := degreeOf_monomial_le k 1 c
      omega
    · rw [totalDegree_neg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
      exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_monomial_le k c) hb)
    · rw [show monomial (k + Finsupp.single 1 d) c = monomial k c * X 1 ^ d by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]]
      ring

/-- Every polynomial is congruent modulo `y ^ d + B` to one of `y`-degree below `d` and of no
larger total degree. -/
theorem exists_remainder (hy : B.degreeOf 1 < d) (hb : B.totalDegree ≤ d)
    (H : MvPolynomial (Fin 2) R) :
    ∃ G : MvPolynomial (Fin 2) R, G.degreeOf 1 < d ∧ G.totalDegree ≤ H.totalDegree ∧
      X 1 ^ d + B ∣ H - G := by
  suffices ∀ n, d ≤ n → ∀ H : MvPolynomial (Fin 2) R, H.degreeOf 1 < n →
      ∃ G : MvPolynomial (Fin 2) R, G.degreeOf 1 < d ∧ G.totalDegree ≤ H.totalDegree ∧
        X 1 ^ d + B ∣ H - G from
    this (max d (H.degreeOf 1 + 1)) (le_max_left _ _) H (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun H hH => ⟨H, hH, le_rfl, by simp⟩
  | succ n hn ih =>
    intro H hH
    have hm (m) (hm : m ∈ H.support) : m 1 ≤ n :=
      (monomial_le_degreeOf 1 hm).trans (Nat.lt_succ_iff.mp hH)
    choose! T hT using fun m hmem => exists_step hy hb hn m (hm m hmem) (H.coeff m)
    obtain ⟨G, hG, hGH, hdvd⟩ := ih (∑ m ∈ H.support, T m) <|
      (degreeOf_sum_le _ _ _).trans_lt <|
        (Finset.sup_lt_iff (show ⊥ < n by simp; omega)).2 fun m hm => (hT m hm).1
    refine ⟨G, hG, hGH.trans (totalDegree_finsetSum_le fun m hm =>
      (hT m hm).2.1.trans (le_totalDegree hm)), ?_⟩
    have hsum : X 1 ^ d + B ∣ H - ∑ m ∈ H.support, T m := by
      nth_rewrite 1 [H.as_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun m hm => (hT m hm).2.2
    simpa using dvd_add hsum hdvd

/-- A multiple of `y ^ d + B` of `y`-degree below `d` vanishes, over any commutative ring. -/
theorem eq_zero_of_dvd (hy : B.degreeOf 1 < d) {G : MvPolynomial (Fin 2) R}
    (hG : G.degreeOf 1 < d) (h : X 1 ^ d + B ∣ G) : G = 0 := by
  obtain ⟨Q, rfl⟩ := h
  by_contra hne
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hne
  have h1 := degreeOf_mul_X_self_pow_eq_add_of_ne_zero 1 d hQ
  have h2 := degreeOf_mul_le 1 Q B
  rw [mul_comm, mul_add, degreeOf_add_eq_of_degreeOf_lt (by omega)] at hG
  omega

end MonicPlaneReduction

/-- Choose a single linear reduction on all filtered pieces. In particular
the exact column of a primitive is unchanged after reducing the primitive
itself. This is needed at the central fibre as well as at smooth marks. -/
theorem monic_plane_reduction {R : Type} [CommRing R] {d : ℕ} (hd : 0 < d)
    (B : MvPolynomial (Fin 2) R) (hy : B.degreeOf 1 < d) (hb : B.totalDegree ≤ d) :
    let F := X (1 : Fin 2) ^ d + B
    let J := fun H : MvPolynomial (Fin 2) R =>
      pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F
    ∃ ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R,
      (∀ H, (ρ H).degreeOf 1 < d) ∧
      (∀ H, (ρ H).totalDegree ≤ H.totalDegree) ∧
      (∀ H, F ∣ H - ρ H) ∧
      (∀ H, H.degreeOf 1 < d → ρ H = H) ∧
      (∀ H, ρ H = 0 ↔ F ∣ H) ∧
      ∀ H, ρ (J (ρ H)) = ρ (J H) := by
  intro F J
  choose r hr hrt hrd using MonicPlaneReduction.exists_remainder hy hb
  have huniq {H G : MvPolynomial (Fin 2) R} (hG : G.degreeOf 1 < d) (h : F ∣ H - G) :
      r H = G := by
    refine sub_eq_zero.1 (MonicPlaneReduction.eq_zero_of_dvd hy
      ((degreeOf_sub_le 1 _ _).trans_lt (max_lt (hr H) hG)) ?_)
    simpa using dvd_sub h (hrd H)
  let ρ : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
    { toFun := r
      map_add' := fun H K => huniq
        ((degreeOf_add_le 1 _ _).trans_lt (max_lt (hr H) (hr K)))
        (by simpa [add_sub_add_comm] using dvd_add (hrd H) (hrd K))
      map_smul' := fun c H => by
        refine huniq ?_ ?_
        · rw [RingHom.id_apply, smul_eq_C_mul]
          exact (degreeOf_C_mul_le _ _ _).trans_lt (hr H)
        · rw [RingHom.id_apply, ← smul_sub, smul_eq_C_mul]
          exact (hrd H).mul_left _ }
  have hker (H) : ρ H = 0 ↔ F ∣ H :=
    ⟨fun h => by simpa [show r H = 0 from h] using hrd H,
      fun h => huniq (by simpa using hd) (by simpa using h)⟩
  refine ⟨ρ, hr, hrt, hrd, fun H hH => huniq hH (by simp), hker, fun H => ?_⟩
  obtain ⟨Q, hQ⟩ := hrd H
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub, hker]
  refine ⟨J Q, ?_⟩
  have h0 : pderiv 0 H - pderiv 0 (ρ H) = pderiv 0 (F * Q) := by rw [← map_sub]; exact congrArg _ hQ
  have h1 : pderiv 1 H - pderiv 1 (ρ H) = pderiv 1 (F * Q) := by rw [← map_sub]; exact congrArg _ hQ
  rw [pderiv_mul] at h0 h1
  simp only [J]
  linear_combination pderiv 1 F * h0 - pderiv 0 F * h1

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
