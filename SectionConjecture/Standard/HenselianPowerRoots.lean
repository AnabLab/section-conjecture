import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import SectionConjecture.Standard.PadicValuationRing

/-!
# Roots of elements close to `1` in a henselian ring of mixed characteristic

In a henselian local ring, `1 + ℓ² c` is an `ℓ`-th power if `c` lies in the maximal ideal
(`exists_pow_eq_one_add_sq_mul`). If `p` is in the maximal ideal, every `1 + p³ c` is therefore
an `ℓ`-th power, for all primes `ℓ` including `p` (`exists_pow_eq_one_add_pow_three`). This
applies to the valuation ring of a finite extension of `ℚ_p`
(`henselianLocalRing_of_finiteDimensional`).
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

/-- The binomial formula to second order, with the remainder a polynomial in `s`:
`(s + ℓ c) ^ ℓ = s ^ ℓ + ℓ² c (s ^ (ℓ - 1) + c g(s))` with `deg g ≤ ℓ - 2`. -/
private theorem exists_binomial {R : Type*} [CommRing R] (m : ℕ) (c : R) :
    ∃ g : R[X], g.natDegree ≤ m ∧ ∀ s : R, (s + (m + 2 : ℕ) * c) ^ (m + 2) =
      s ^ (m + 2) + (m + 2 : ℕ) ^ 2 * c * (s ^ (m + 1) + c * g.eval s) := by
  refine ⟨∑ j ∈ Finset.range (m + 1),
    C (((m + 2 : ℕ) : R) ^ j * c ^ j * ((m + 2).choose (j + 2) : R)) * X ^ (m - j), ?_, fun s ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [add_comm s, add_pow, Finset.sum_range_succ', Finset.sum_range_succ', eval_finsetSum]
    have h : ∑ j ∈ Finset.range (m + 1), (((m + 2 : ℕ) : R) * c) ^ (j + 1 + 1) *
        s ^ (m + 2 - (j + 1 + 1)) * ((m + 2).choose (j + 1 + 1) : R) =
        (m + 2 : ℕ) ^ 2 * c * (c * ∑ j ∈ Finset.range (m + 1),
          eval s (C (((m + 2 : ℕ) : R) ^ j * c ^ j * ((m + 2).choose (j + 2) : R)) *
            X ^ (m - j))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, show m + 2 - (j + 1 + 1) = m - j by omega]
      ring
    rw [h]
    simp
    ring

/-- In a henselian local ring, `1 + ℓ² c` with `c` in the maximal ideal is an `ℓ`-th power,
`ℓ ≥ 2`. Hensel's lemma for the monic polynomial `s ^ ℓ - s ^ (ℓ - 1) - c g(s)` at `1` gives a
unit `s` with `((s + ℓ c) / s) ^ ℓ = 1 + ℓ² c`. -/
theorem exists_pow_eq_one_add_sq_mul {R : Type*} [CommRing R] [HenselianLocalRing R] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {c : R} (hc : c ∈ maximalIdeal R) : ∃ t : R, t ^ ℓ = 1 + ℓ ^ 2 * c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  obtain ⟨g, hg, hgs⟩ := exists_binomial m c
  let f : R[X] := X ^ (m + 2) - (X ^ (m + 1) + C c * g)
  have hdeg : (X ^ (m + 1) + C c * g).natDegree ≤ m + 1 :=
    natDegree_add_le_of_degree_le (natDegree_X_pow_le _)
      ((natDegree_C_mul_le _ _).trans (hg.trans (Nat.le_succ m)))
  have hf : f.Monic :=
    monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le hdeg)))
  have h0 : f.eval 1 ∈ maximalIdeal R := by
    have : f.eval 1 = -(c * g.eval 1) := by simp [f]
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ hc)
  have h1 : IsUnit (f.derivative.eval 1) := by
    have : f.derivative.eval 1 = 1 - c * g.derivative.eval 1 := by
      simp [f]
    rw [this]
    by_contra h
    have h2 := add_mem ((mem_maximalIdeal _).2 h)
      (Ideal.mul_mem_right (g.derivative.eval 1) _ hc)
    rw [sub_add_cancel] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  obtain ⟨s, hs, hs1⟩ := HenselianLocalRing.is_henselian f hf 1 h0 h1
  have hsu : IsUnit s := by
    by_contra h
    have h2 := sub_mem ((mem_maximalIdeal _).2 h) hs1
    rw [sub_sub_cancel] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  obtain ⟨u, rfl⟩ := hsu
  have hs' : (u : R) ^ (m + 2) = u ^ (m + 1) + c * g.eval (u : R) := by
    have h : f.eval (u : R) = 0 := hs
    simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  refine ⟨(u + (m + 2 : ℕ) * c) * (u⁻¹ : Rˣ), ?_⟩
  have h2 : (u : R) ^ (m + 2) * ((u⁻¹ : Rˣ) : R) ^ (m + 2) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [mul_pow, hgs, ← hs']
  linear_combination (1 + ((m + 2 : ℕ) : R) ^ 2 * c) * h2

/-- If `p` is in the maximal ideal, then `ℓ² p` divides `p³` for every prime `ℓ`. -/
theorem sq_mul_dvd_pow_three {R : Type*} [CommRing R] [IsLocalRing R] {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hpm : ¬ IsUnit (p : R)) : (ℓ : R) ^ 2 * p ∣ (p : R) ^ 3 := by
  rcases eq_or_ne ℓ p with rfl | h
  · exact ⟨1, by ring⟩
  · have hu : IsUnit (ℓ : R) := by
      have h1 : IsCoprime (ℓ : ℤ) p :=
        Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hℓ hp).2 h)
      obtain ⟨a, b, hab⟩ := h1
      have h2 : (a : R) * ℓ + b * p = 1 := by exact_mod_cast congrArg (Int.cast (R := R)) hab
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one h2 with h | h
      · exact isUnit_of_mul_isUnit_right h
      · exact absurd (isUnit_of_mul_isUnit_right h) hpm
    exact (hu.pow 2).mul_left_dvd.2 (dvd_pow_self _ three_ne_zero)

/-- In a henselian local ring with `p` in the maximal ideal, every `1 + p³ c` is an `ℓ`-th power,
for every prime `ℓ`. -/
theorem exists_pow_eq_one_add_pow_three {R : Type*} [CommRing R] [HenselianLocalRing R]
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpm : ¬ IsUnit (p : R)) (c : R) :
    ∃ t : R, t ^ ℓ = 1 + p ^ 3 * c := by
  obtain ⟨b, hb⟩ := sq_mul_dvd_pow_three hp hℓ hpm
  obtain ⟨t, ht⟩ := exists_pow_eq_one_add_sq_mul hℓ.two_le
    (Ideal.mul_mem_right (b * c) _ ((mem_maximalIdeal _).2 hpm))
  exact ⟨t, by rw [ht, hb]; ring⟩

/-- A valuation ring `V` of a finite extension `F` of `ℚ_p` in which `p` is not a unit, with
`V / pV` finite, is the integral closure of `ℤ_p`. So every element of `F` becomes integral after
multiplication by a power of `p`, and `V` is henselian. -/
theorem henselianLocalRing_of_finiteDimensional {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (V : ValuationSubring F)
    (hpV : ¬ IsUnit (p : V)) [Finite (V ⧸ Ideal.span {(p : V)})] :
    HenselianLocalRing V ∧ ∀ x : F, ∃ n : ℕ, (p : F) ^ n * x ∈ V := by
  let : Algebra ℤ_[p] F := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq' rfl
  have hV := algebraMap_mem_iff_norm_le_one V hpV
  have hint := mem_iff_isIntegral F V hV
  constructor
  · let e : integralClosure ℤ_[p] F ≃+* V :=
      RingEquiv.subringCongr (show (integralClosure ℤ_[p] F).toSubring = V.toSubring from
        Subring.ext fun x ↦ (hint x).symm)
    let : Algebra ℤ_[p] V := ((e : integralClosure ℤ_[p] F →+* V).comp
      (algebraMap ℤ_[p] (integralClosure ℤ_[p] F))).toAlgebra
    have : Algebra.IsIntegral ℤ_[p] V := ⟨fun x ↦ by
      obtain ⟨y, rfl⟩ := e.surjective x
      exact (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) y).map
        (AlgHom.mk (e : integralClosure ℤ_[p] F →+* V) fun _ ↦ rfl :
          integralClosure ℤ_[p] F →ₐ[ℤ_[p]] V)⟩
    exact OAI.NumberTheory.Transcendence.Hensel.henselian_of_integral (R := ℤ_[p]) (B := V)
  · intro x
    obtain ⟨⟨a, ha⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors ℤ_[p]) (Rₘ := ℚ_[p]) x (Algebra.IsIntegral.isIntegral x)
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    refine ⟨a.valuation, (hint _).2 ?_⟩
    have h' := h.smul ((PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]ˣ).1
    convert h' using 1
    change _ = _ • (a • x)
    rw [smul_smul]
    nth_rw 3 [PadicInt.unitCoeff_spec ha0]
    rw [← mul_assoc, Units.inv_mul, one_mul, Algebra.smul_def, map_pow, map_natCast]

end SectionConjecture.Standard
