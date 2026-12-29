import Mathlib.GroupTheory.SpecificGroups.Cyclic
import SectionConjecture.Phase2.DeepLevels

/-!
# The value group at an irrational point

For §4, `lem:annular-unit` and `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). At an irrational level of a rational function
`u` the values of constants and the value of one function generate the whole
value group. The exponent of this last generator is uniquely determined.
Thus a slope prime to ℓ detects a class modulo ℓ.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped IntermediateField
open WeilCurves.FunctionField

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {O : ValuationSubring C} {ϖ : C} {u : K} {x : ℝ}

/-- A common exponent for all values over a finite extension. The difference
of two indices of nonzero coefficients of the minimal polynomial suffices
for any one nonzero element. -/
private theorem exists_value_factorial (E : Type) [Field E] [Algebra E K]
    [FiniteDimensional E K] (v : Valuation K Γ) {y : K} (hy : y ≠ 0) :
    ∃ b : E, v y ^ (Module.finrank E K).factorial = v (algebraMap E K b) := by
  let q := minpoly E y
  have hq := ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := E) y)).map
    (algebraMap E K)).ne_zero
  have hqy : (q.map (algebraMap E K)).eval y = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨i, j, hij, hi, hj, hv⟩ := exists_valuation_coeff_eq_mul_pow v hq hy hqy
  have hj' : j ≤ Module.finrank E K :=
    (Polynomial.le_natDegree_of_ne_zero hj).trans
      (Polynomial.natDegree_map_le.trans (minpoly.natDegree_le y))
  obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij)
    ((Nat.sub_le j i).trans hj')
  simp only [Polynomial.coeff_map] at hj hv
  refine ⟨(q.coeff i / q.coeff j) ^ r, ?_⟩
  rw [hr, pow_mul, map_pow, map_pow, map_div₀, map_div₀, hv,
    mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff v).mpr hj)]

/-- The irrational level rules out any relation between a nonzero power of the
value of the parameter and a constant value. -/
theorem AtLevel.eq_zero_of_zpow_eq (h : AtLevel O ϖ u x v)
    (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O) (hu : u ≠ 0) (hx : 0 < x)
    (hxi : Irrational x) {J : ℤ} {c : C} (he : v u ^ J = v (algebraMap C K c)) :
    J = 0 := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at he
    exact zpow_ne_zero J ((Valuation.ne_zero_iff v).mpr hu) he
  obtain ⟨m, hm, i, hi⟩ := hT c hc
  have h1 : O.valuation (1 : C) ^ 1 = O.valuation ϖ ^ (0 : ℤ) := by simp
  have hh : (i : ℝ) / m + (0 : ℤ) * x = (0 : ℤ) / (1 : ℝ) + J * x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h.monomial_lt hϖ hu hx hc hm one_pos hi h1 (J := 0) (J' := J)
        (by simpa using hlt)
      simp [he] at this
    · have := h.monomial_lt hϖ hu hx one_ne_zero one_pos hm h1 hi (J := J) (J' := 0)
        (by simpa using hlt)
      simp [he] at this
  simp only [Int.cast_zero, zero_mul, add_zero, zero_div, zero_add] at hh
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hz := (eq_zero_of_irrational hxi (A := -i) (B := J * m) (by
    push_cast
    rw [mul_right_comm, ← hh, div_mul_cancel₀ _ hm', neg_add_cancel])).2
  exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hm.ne')

/-- The value of `s` freely generates the value group modulo the values of constants. -/
structure IsValueGenerator (C : Type) [Field C] [Algebra C K]
    (v : Valuation K Γ) (s : K) : Prop where
  ne_zero : s ≠ 0
  monomial : ∀ y : K, y ≠ 0 →
    ∃ (c : C) (j : ℤ), c ≠ 0 ∧ v y = v (algebraMap C K c) * v s ^ j
  independent : ∀ (j : ℤ) (c : C), v s ^ j = v (algebraMap C K c) → j = 0

/-- After raising values to a common power `N`, take the subgroup of exponents
of `u` that occur. Divisibility of the constant group removes the coefficient
from each monomial. A generator of the subgroup then gives a primitive value. -/
theorem AtLevel.exists_valueGenerator [IsAlgClosed C] [IsFunctionField C K]
    (h : AtLevel O ϖ u x v) (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    (hu : Transcendental C u) (hx : 0 < x) (hxi : Irrational x) :
    ∃ s : K, IsValueGenerator C v s := by
  have := finiteDimensional_adjoin hu
  let N := (Module.finrank C⟮u⟯ K).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hu0 := ne_zero_of_transcendental hu
  have hvu := (Valuation.ne_zero_iff v).mpr hu0
  let H : AddSubgroup ℤ :=
    { carrier := {j | ∃ y : K, v y ^ N = v u ^ j}
      zero_mem' := ⟨1, by rw [map_one, one_pow, zpow_zero]⟩
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        exact ⟨y * z, by rw [map_mul, mul_pow, hy, hz, zpow_add₀ hvu]⟩
      neg_mem' := by
        rintro a ⟨y, hy⟩
        exact ⟨y⁻¹, by rw [map_inv₀, inv_pow, hy, zpow_neg]⟩ }
  obtain ⟨d, hd⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp inferInstance
  have hd0 : d ≠ 0 := by
    have hn : (N : ℤ) ∈ H := ⟨u, (zpow_natCast (v u) N).symm⟩
    rw [← hd, Int.mem_zmultiples_iff] at hn
    exact ne_zero_of_dvd_ne_zero (by exact_mod_cast hN.ne') hn
  have hdH : d ∈ H := by rw [← hd, Int.mem_zmultiples_iff]
  obtain ⟨s, hs⟩ := hdH
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hN.ne'] at hs
    exact zpow_ne_zero _ hvu hs.symm
  refine ⟨s, hs0, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb⟩ := exists_value_factorial C⟮u⟯ v hy
    change v y ^ N = v (b : K) at hb
    have hb0 : (b : K) ≠ 0 := by
      intro e
      rw [e, map_zero] at hb
      exact pow_ne_zero N ((Valuation.ne_zero_iff v).mpr hy) hb
    obtain ⟨c, j, hc, hj⟩ := exists_monomial_of_mem_adjoin hT hϖ hu hx hxi b.2 hb0
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hN
    have ha : a ≠ 0 := fun e ↦ hc (by rw [e, zero_pow hN.ne'])
    have ha' := (Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap C K)).mpr ha)
    rw [hj v h, map_pow, map_pow] at hb
    have hjH : j ∈ H := by
      refine ⟨y / algebraMap C K a, ?_⟩
      rw [map_div₀, div_pow, hb, mul_div_cancel_left₀ _ (pow_ne_zero _ ha')]
    rw [← hd, Int.mem_zmultiples_iff] at hjH
    obtain ⟨m, rfl⟩ := hjH
    refine ⟨a, m, ha, (pow_left_inj₀ zero_le zero_le hN.ne').mp ?_⟩
    rw [hb, mul_pow, zpow_mul, ← hs, ← zpow_natCast (v s) N, zpow_comm, zpow_natCast]
  · intro j c e
    have hpow : v u ^ (d * j) = v (algebraMap C K (c ^ N)) := by
      rw [zpow_mul, ← hs, ← zpow_natCast (v s) N, zpow_comm, e, zpow_natCast, map_pow, map_pow]
    exact (mul_eq_zero.mp (h.eq_zero_of_zpow_eq hT hϖ hu0 hx hxi hpow)).resolve_left hd0

/-- With respect to a primitive value, two monomials of the same value
have the same exponent. -/
theorem IsValueGenerator.eq_exponent {s : K} (hs : IsValueGenerator C v s)
    {a b : C} (ha : a ≠ 0) {i j : ℤ}
    (he : v (algebraMap C K a) * v s ^ i = v (algebraMap C K b) * v s ^ j) :
    i = j := by
  have ha' := (Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap C K)).mpr ha)
  have hs' := (Valuation.ne_zero_iff v).mpr hs.ne_zero
  apply sub_eq_zero.mp
  apply hs.independent _ (b / a)
  rw [zpow_sub₀ hs', map_div₀, map_div₀, div_eq_div_iff (zpow_ne_zero _ hs') ha', mul_comm]
  exact he

/-- A value is an `ℓ`-th power exactly when the exponent of the generator
is divisible by `ℓ`. The constant factor always has a root. -/
theorem IsValueGenerator.exists_pow_iff_dvd [IsAlgClosed C] {s : K}
    (hs : IsValueGenerator C v s) {ℓ : ℕ} (hℓ : 0 < ℓ) {g : K} {c : C}
    {i : ℤ} (hc : c ≠ 0) (hg : v g = v (algebraMap C K c) * v s ^ i) :
    (∃ z : K, v g = v z ^ ℓ) ↔ (ℓ : ℤ) ∣ i := by
  constructor
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow hℓ.ne', hg] at hz
      exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr ((map_ne_zero _).mpr hc))
        (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hs.ne_zero)) hz
    obtain ⟨b, j, -, hj⟩ := hs.monomial z hz0
    refine ⟨j, hs.eq_exponent (b := b ^ ℓ) hc ?_⟩
    rw [← hg, hz, hj, mul_pow, map_pow, map_pow, mul_comm (ℓ : ℤ), zpow_mul, zpow_natCast]
  · rintro ⟨j, rfl⟩
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hℓ
    refine ⟨algebraMap C K b * s ^ j, ?_⟩
    rw [hg, map_mul, map_zpow₀, mul_pow, map_pow, map_pow, mul_comm (ℓ : ℤ), zpow_mul,
      zpow_natCast]

end SectionConjecture.Phase2.DeepLevels
