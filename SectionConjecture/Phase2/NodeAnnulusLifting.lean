import SectionConjecture.Phase2.NodeAnnulusSlope
import SectionConjecture.Standard.FiniteCurveField
import SectionConjecture.Standard.GeometricDivisor
import SectionConjecture.Standard.PuncturedLine

/-!
# Lifting a detected class to prime-power order

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026).
Given a function detecting a prime on a node annulus, divide its divisor by the
prime, then use divisibility of the geometric Jacobian to represent this quotient
modulo the remaining power. The resulting correction is itself a prime-th power,
so the original valuation still detects the class.
-/

open ValuationSubring

namespace SectionConjecture.Phase2.NodeAnnulus

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {Z : IntermediateField (Kbar k F) (Ω F)}

/-- Divisibility of the orders on the curve gives an attained power at every
horizontal valuation of the ambient field. -/
private theorem value_power_of_dvd_ord (hZ : IsCurveFunctionField (Kbar k F) Z)
    {n : ℕ} {g : Z} (hg : g ≠ 0) (hd : ∀ Q : Place (Kbar k F) Z, (n : ℤ) ∣ Q.ord g)
    {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) :
    ∃ b ∈ Z, V.valuation (g : Ω F) = V.valuation b ^ n := by
  let := hZ.isFunctionField
  let W := V.comap (algebraMap Z (Ω F))
  by_cases h : W = ⊤
  · have le (x : Z) : V.valuation (x : Ω F) ≤ 1 := by
      rw [V.valuation_le_one_iff]
      change x ∈ W
      rw [h]
      trivial
    refine ⟨1, one_mem _, ?_⟩
    rw [map_one, one_pow]
    have hv := le g⁻¹
    change V.valuation (g : Ω F)⁻¹ ≤ 1 at hv
    have hg0 : (g : Ω F) ≠ 0 := (map_ne_zero (algebraMap Z (Ω F))).mpr hg
    rw [map_inv₀, inv_le_one₀ (V.valuation.pos_iff.mpr hg0)] at hv
    exact le_antisymm (le g) hv
  let Q : WeilCurves.FunctionField.Place (Kbar k F) Z :=
    ⟨W, h, fun a => coe_mem_of_liesOver hV a⟩
  have he : (V.valuation.comap (algebraMap Z (Ω F))).IsEquiv Q.valuation := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    rw [Valuation.comap_apply, V.valuation_le_one_iff, ← Q.mem_iff_valuation_le_one]
    rfl
  obtain ⟨m, hm⟩ := hd (Place.ofWC Q)
  obtain ⟨u, hu, hu1⟩ := (Place.ofWC Q).exists_ord_one_ne_zero
  rw [Place.ord_ofWC] at hm hu1
  let b := u ^ m
  have hb : b ≠ 0 := zpow_ne_zero _ hu
  refine ⟨(b : Ω F), b.property, ?_⟩
  change V.valuation (algebraMap Z (Ω F) g) = V.valuation (algebraMap Z (Ω F) b) ^ n
  rw [← map_pow, ← map_pow]
  apply (he.eq_iff (r := g) (s := b ^ n)).mpr
  rw [Q.valuation_eq_exp hg, Q.valuation_eq_exp (pow_ne_zero _ hb), Q.ord_pow,
    show Q.ord b = m by rw [show b = u ^ m from rfl, Q.ord_zpow, hu1, mul_one], hm]

/-- Correct a function whose divisor is divisible by `q` by a `q`-th power, so
the corrected divisor is divisible by `q * m`. -/
private theorem correct_divisor {K L : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [Algebra K L] (hL : IsCurveFunctionField K L) {q m : ℕ}
    (hq : 0 < q) (hm : 0 < m) (g : Lˣ) (hd : ∀ Q : Place K L, (q : ℤ) ∣ Q.ord (g : L)) :
    ∃ f : Lˣ, ∀ Q : Place K L, ((q * m : ℕ) : ℤ) ∣ Q.ord ((g : L) / (f : L) ^ q) := by
  obtain ⟨D, hD⟩ := exists_degZero_of_dvd_ord hL hq g hd
  obtain ⟨f, E, hf⟩ := Standard.exists_principalOfCurve_add_nsmul_of_dvd_deg hL hm D.val
    (by rw [show D.val.deg = 0 from D.property]; exact dvd_zero _)
  refine ⟨f, fun Q => ⟨E Q, ?_⟩⟩
  have he := DFunLike.congr_fun hD Q
  rw [Divisor.principalOfCurve_apply, hf, Finsupp.smul_apply, Finsupp.add_apply,
    Divisor.principalOfCurve_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at he
  let := hL.isFunctionField
  rw [← Place.ord_toWC, Q.toWC.ord_div g.ne_zero (pow_ne_zero _ f.ne_zero),
    Q.toWC.ord_pow, Place.ord_toWC, Place.ord_toWC, he, Nat.cast_mul]
  ring

/-- Increasing the horizontal exponent leaves the same detecting point
on the annulus. The new witness belongs to the same field. -/
theorem lift_detected [CharZero k] (hF : IsCurveFunctionField k F)
    (hZ : IsCurveFunctionField (Kbar k F) Z) {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {g : Ω F} (hg : g ∈ Z)
    (hd : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ b ∈ Z, V.valuation g = V.valuation b ^ q)
    {U : ValuationSubring (Ω F)} (hu : ∀ b ∈ Z, U.valuation g ≠ U.valuation b ^ q) :
    ∃ a ∈ Z, (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ b ∈ Z, V.valuation a = V.valuation b ^ (q ^ r)) ∧
      ∀ b ∈ Z, U.valuation a ≠ U.valuation b ^ q := by
  let : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hu 0 (zero_mem _) (by rw [map_zero, zero_pow hq.ne'])
  let c : Zˣ := Units.mk0 ⟨g, hg⟩ fun he => hg0 (congrArg Subtype.val he)
  obtain ⟨f, hf⟩ := correct_divisor hZ hq (pow_pos hq s) c (dvd_ord_of_ambient_value hF hq hZ c hd)
  have hf0 : ((f : Z) : Ω F) ≠ 0 := (map_ne_zero (algebraMap Z (Ω F))).mpr f.ne_zero
  refine ⟨g / ((f : Z) : Ω F) ^ q, div_mem hg (pow_mem (f : Z).property _), ?_, ?_⟩
  · intro P V hV
    rw [pow_succ']
    exact value_power_of_dvd_ord hZ (div_ne_zero c.ne_zero (pow_ne_zero _ f.ne_zero)) hf hV
  · simpa only [pow_one] using nonpower_div_pow (Z := Z) (r := 1) zero_lt_one hu
      (f : Z).property hf0

/-- The two coordinates of the cyclic cover generate a curve function field.
The rational coordinate is transcendental, and adjoining the second
coordinate gives a finite extension. -/
theorem curve_of_coordinates (hF : IsCurveFunctionField k F) {t : Ω F}
    (ht : t ∉ Kbar k F) (z : Ω F) :
    let K := IntermediateField.adjoin (Kbar k F) {t}
    IsCurveFunctionField (Kbar k F)
      ((IntermediateField.adjoin K {z}).restrictScalars (Kbar k F)) := by
  intro K
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : Algebra.IsAlgebraic K (Ω F) := isAlgebraic_adjoin_of_notMem_Kbar hF ht
  have hK : IsCurveFunctionField (Kbar k F) K :=
    Standard.isCurveFunctionField_of_algEquiv_ratFunc
      (RatFunc.algEquivOfTranscendental t (transcendental_of_notMem_Kbar ht)).symm
  let : FiniteDimensional K (IntermediateField.adjoin K {z}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  exact @Standard.curve_of_finite_extension_of_isAlgClosed (Kbar k F) K
    (IntermediateField.adjoin K {z}) _ _ _ _ _ _ _
    (IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) _ hK

end SectionConjecture.Phase2.NodeAnnulus
