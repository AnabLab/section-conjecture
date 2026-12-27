import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import SectionConjecture.Standard.HasseNormFunctionField.LogDerivative
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# Divisor classes of degree zero and places of large degree

Let `K` be a function field over a finite field `k`. For a complex character `χ` of the divisor
class group, let `A_m(χ)` be the sum of `χ` over the effective divisors of degree `m`. If `χ` is
nontrivial on the classes of degree zero, then `A_m(χ) = 0` for large `m`, because by Riemann's
theorem every class of large degree contains the same number of effective divisors
(H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section 5.1). The logarithmic
derivative of `∑ A_m(χ) T^m` is a sum over the places. Comparing it with that of the trivial
character shows: a subgroup of the class group that contains `t [P]` for every place `P` and
every `t` with `n ∣ t deg P` contains all classes of degree zero.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti TauCeti.AlgebraicGeometry Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

namespace ClassCharacter

variable (hK : IsFunctionField k K)

/-- The divisor class group of the function field. -/
abbrev Cl := (Place.orderSystem hK).ClassGroup

/-- The class of a divisor. -/
noncomputable abbrev cl : Divisor k K →+ Cl hK := (Place.orderSystem hK).divisorClass

/-- The prime powers dividing an effective divisor. -/
noncomputable def below (D : Divisor k K) : Finset (Place k K × ℕ) := by
  classical
  exact (D.support.sigma fun P => Icc 1 (D.coeff P).toNat).map
    (Equiv.sigmaEquivProd _ _).toEmbedding

/-- Membership in the set of pairs below a divisor. -/
theorem mem_below {D : Divisor k K} {x : Place k K × ℕ} :
    x ∈ below D ↔ 1 ≤ x.2 ∧ (x.2 : ℤ) ≤ D.coeff x.1 := by
  classical
  rw [below, mem_map_equiv, Finset.mem_sigma, mem_Icc, WeilDivisor.mem_support_iff]
  change (D.coeff x.1 ≠ 0 ∧ 1 ≤ x.2 ∧ x.2 ≤ (D.coeff x.1).toNat) ↔ _
  omega

/-- The degree of an effective divisor is the sum of the degrees over the pairs below it. -/
theorem sum_below {D : Divisor k K} (hD : 0 ≤ D) :
    ∑ x ∈ below D, (x.1.degree : ℂ) = (Divisor.degree D : ℂ) := by
  classical
  rw [below, sum_map, sum_sigma, Divisor.degree_eq_sum_support, Int.cast_sum]
  refine sum_congr rfl fun P _ => ?_
  have h : 0 ≤ D P := hD P
  change ∑ _i ∈ Icc 1 (D P).toNat, (P.degree : ℂ) = _
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.add_sub_cancel]
  congr 1
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (Int.toNat_of_nonneg h)

/-- The effective divisor `D - i P` for a prime power dividing `D`. -/
theorem le_iff_mem_below {D : Divisor k K} (hD : 0 ≤ D) {x : Place k K × ℕ} (hx : 1 ≤ x.2) :
    x.2 • WeilDivisor.ofPoint x.1 ≤ D ↔ x ∈ below D := by
  classical
  rw [mem_below]
  constructor
  · intro h
    have := WeilDivisor.coeff_le_coeff h x.1
    rw [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at this
    exact ⟨hx, this⟩
  · rintro ⟨_, h⟩ P
    change WeilDivisor.coeff _ P ≤ WeilDivisor.coeff _ P
    rw [WeilDivisor.coeff_nsmul]
    by_cases hP : P = x.1
    · rw [hP, WeilDivisor.coeff_ofPoint_self, mul_one]
      exact h
    · rw [WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero]
      exact hD P

/-- The nonzero functions `z` with `div z + C ≥ 0`, sent to the effective divisor `div z + C`. -/
noncomputable def toEffective (C : Divisor k K) (z : {z : Kˣ // (z : K) ∈ riemannRochSpace C}) :
    {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C} :=
  ⟨Divisor.principal hK z.1 + C, (mem_riemannRochSpace_units_iff hK).mp z.2, by
    rw [map_add, (Divisor.divisorClass_eq_zero_iff hK).mpr ⟨z.1, rfl⟩, zero_add]⟩

/-- Every effective divisor in the class of `C` comes from a Riemann–Roch section. -/
theorem toEffective_surjective (C : Divisor k K) : Function.Surjective (toEffective hK C) := by
  rintro ⟨D, hD, hcl⟩
  obtain ⟨z, hz⟩ := (Divisor.divisorClass_eq_zero_iff hK (D := D - C)).mp (by
    rw [map_sub, hcl, sub_self])
  have he : Divisor.principal hK z + C = D := by rw [hz, sub_add_cancel]
  exact ⟨⟨z, (mem_riemannRochSpace_units_iff hK).mpr (he ▸ hD)⟩, Subtype.ext he⟩

/-- The functions with the same divisor are the constant multiples. -/
theorem card_fiber_toEffective (hex : IsIntegrallyClosedIn k K) (C : Divisor k K)
    (D : {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C}) :
    Nat.card {z // toEffective hK C z = D} = Nat.card kˣ := by
  obtain ⟨z₀, rfl⟩ := toEffective_surjective hK C D
  have hmul : ∀ c : kˣ, Divisor.principal hK (Units.map (algebraMap k K : k →* K) c * z₀.1) =
      Divisor.principal hK z₀.1 := fun c => by
    rw [Divisor.principal_mul, (Divisor.principal_eq_zero_iff hK hex _).mpr ⟨c, rfl⟩, zero_add]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun c : kˣ => ⟨⟨Units.map (algebraMap k K : k →* K) c * z₀.1, ?_⟩, ?_⟩) ⟨?_, ?_⟩)
  · rw [mem_riemannRochSpace_units_iff hK, hmul]
    exact (mem_riemannRochSpace_units_iff hK).mp z₀.2
  · exact Subtype.ext (congrArg (· + C) (hmul c))
  · intro c d h
    have h' := congrArg (fun x => (x.1.1 : K)) h
    simp only [Units.val_mul] at h'
    exact Units.ext ((algebraMap k K).injective (mul_right_cancel₀ z₀.1.ne_zero h'))
  · rintro ⟨⟨z, hz⟩, h⟩
    have h' : Divisor.principal hK z = Divisor.principal hK z₀.1 :=
      add_right_cancel (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hK hex h'
    exact ⟨c, Subtype.ext (Subtype.ext (Units.ext hc.symm))⟩

variable [Finite k]

/-- The effective divisors of degree `m`. -/
noncomputable def eff (m : ℕ) : Finset (Divisor k K) :=
  Set.Finite.toFinset (s := {D | 0 ≤ D ∧ Divisor.degree D = m})
    ((Divisor.finite_setOf_isEffective_degree_le hK m).subset
      fun D (hD : 0 ≤ D ∧ Divisor.degree D = m) =>
        ⟨WeilDivisor.isEffective_iff_zero_le.mpr hD.1, hD.2.le⟩)

/-- The effective divisors of degree `m`. -/
theorem mem_eff {m : ℕ} {D : Divisor k K} : D ∈ eff hK m ↔ 0 ≤ D ∧ Divisor.degree D = m := by
  rw [eff, Set.Finite.mem_toFinset]
  rfl

/-- The pairs of a place `P` and an integer `i ≥ 1` with `i deg P = m`. -/
noncomputable def powers (m : ℕ) : Finset (Place k K × ℕ) := by
  classical
  exact ((Place.finite_setOf_degree_le hK m).toFinset ×ˢ range (m + 1)).filter
    fun x => 1 ≤ x.2 ∧ x.2 * x.1.degree = m

/-- Membership in the set of prime powers of degree `m`. -/
theorem mem_powers {m : ℕ} {x : Place k K × ℕ} :
    x ∈ powers hK m ↔ 1 ≤ x.2 ∧ x.2 * x.1.degree = m := by
  classical
  rw [powers, mem_filter, mem_product, Set.Finite.mem_toFinset, mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · exact (Nat.le_mul_of_pos_left _ h.1).trans h.2.le
  · have := x.1.one_le_degree_of_isFunctionField hK
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ this).trans h.2.le)

variable (χ : AddChar (Cl hK) ℂ)

/-- The series `∑ χ(D) T^(deg D)` over the effective divisors `D`. -/
noncomputable def series : PowerSeries ℂ :=
  .mk fun m => ∑ D ∈ eff hK m, χ (cl hK D)

/-- The logarithmic derivative of the series of `χ`, as a sum over prime powers. -/
noncomputable def primeSeries : PowerSeries ℂ :=
  .mk fun m => ∑ x ∈ powers hK m, (x.1.degree : ℂ) * χ (cl hK (WeilDivisor.ofPoint x.1)) ^ x.2

/-- The constant coefficient of the class series is one. -/
theorem coeff_zero_series : PowerSeries.coeff 0 (series hK χ) = 1 := by
  have h : eff hK 0 = {0} := by
    ext D
    rw [mem_eff, mem_singleton]
    refine ⟨fun h => (Divisor.degree_eq_zero_iff hK h.1).mp (by simpa using h.2), ?_⟩
    rintro rfl
    simp
  rw [series, PowerSeries.coeff_mk, h]
  simp

/-- The prime series is the logarithmic derivative of the class series. -/
theorem isLogDeriv : IsLogDeriv (series hK χ) (primeSeries hK χ) := fun m => by
  classical
  rw [PowerSeries.coeff_mul]
  simp only [series, primeSeries, PowerSeries.coeff_mk, mul_sum, sum_mul]
  have hl : ∀ D ∈ eff hK m, (m : ℂ) * χ (cl hK D) =
      ∑ x ∈ below D, (x.1.degree : ℂ) * χ (cl hK D) := fun D hD => by
    have h := (mem_eff hK).mp hD
    rw [← sum_mul, sum_below h.1, h.2, Int.cast_natCast]
  rw [sum_congr rfl hl, sum_sigma']
  simp only [sum_sigma']
  refine sum_bij'
    (i := fun a _ => ⟨(a.2.2 * a.2.1.degree, m - a.2.2 * a.2.1.degree),
      a.1 - a.2.2 • WeilDivisor.ofPoint a.2.1, a.2⟩)
    (j := fun b _ => ⟨b.2.1 + b.2.2.2 • WeilDivisor.ofPoint b.2.2.1, b.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D, x⟩ hx
    rw [Finset.mem_sigma] at hx
    have hD := (mem_eff hK).mp hx.1
    have h1 := (mem_below.mp hx.2).1
    have hle := (le_iff_mem_below hD.1 h1).mpr hx.2
    have hdeg := Divisor.degree_le_of_le hle
    rw [map_nsmul, Divisor.degree_ofPoint, hD.2, nsmul_eq_mul] at hdeg
    have hdeg' : x.2 * x.1.degree ≤ m := by exact_mod_cast hdeg
    simp only [Finset.mem_sigma, mem_antidiagonal]
    refine ⟨by omega, (mem_eff hK).mpr ⟨sub_nonneg.mpr hle, ?_⟩, (mem_powers hK).mpr ⟨h1, rfl⟩⟩
    rw [Divisor.degree_sub, hD.2, map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul,
      Nat.cast_sub hdeg']
    push_cast
    rfl
  · rintro ⟨p, D', x⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal] at hx
    obtain ⟨hp, hD', hx⟩ := hx
    have hD := (mem_eff hK).mp hD'
    have hx' := (mem_powers hK).mp hx
    have hP : (0 : Divisor k K) ≤ x.2 • WeilDivisor.ofPoint x.1 :=
      nsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint _)) _
    rw [Finset.mem_sigma]
    refine ⟨(mem_eff hK).mpr ⟨add_nonneg hD.1 hP, ?_⟩, ?_⟩
    · rw [Divisor.degree_add, hD.2, map_nsmul, Divisor.degree_ofPoint, nsmul_eq_mul, ← hp,
        ← hx'.2]
      push_cast
      ring
    · exact (le_iff_mem_below (add_nonneg hD.1 hP) hx'.1).mp (le_add_of_nonneg_left hD.1)
  · rintro ⟨D, x⟩ _
    simp
  · rintro ⟨p, D', x⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal] at hx
    obtain ⟨hp, hD', hx⟩ := hx
    have hx' := (mem_powers hK).mp hx
    have h2 : m - x.2 * x.1.degree = p.2 := by omega
    simp only [add_sub_cancel_right, hx'.2]
    rw [show m - p.1 = p.2 by omega]
  · rintro ⟨D, x⟩ _
    rw [mul_assoc, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, ← map_nsmul, ← map_add,
      add_sub_cancel]

/-- The number of effective divisors in a class depends only on the dimension of the
Riemann–Roch space. -/
theorem card_effective (hex : IsIntegrallyClosedIn k K) (C : Divisor k K) :
    Nat.card {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C} * Nat.card kˣ + 1 =
      Nat.card k ^ Divisor.dim C := by
  classical
  have := finiteDimensional_riemannRochSpace hK C
  have : Finite (riemannRochSpace C) := Module.finite_of_finite k
  let e : {z : Kˣ // (z : K) ∈ riemannRochSpace C} ≃ {w : riemannRochSpace C // w ≠ 0} :=
    { toFun z := ⟨⟨z.1, z.2⟩, fun h => z.1.ne_zero (congrArg Subtype.val h)⟩
      invFun w := ⟨Units.mk0 w.1.1 fun h => w.2 (Subtype.ext h), w.1.2⟩
      left_inv z := Subtype.ext (Units.ext rfl)
      right_inv w := rfl }
  have : Finite {z : Kˣ // (z : K) ∈ riemannRochSpace C} := Finite.of_equiv _ e.symm
  have : Finite {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C} :=
    Finite.of_surjective _ (toEffective_surjective hK C)
  have := Fintype.ofFinite {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C}
  rw [Divisor.dim, ← Module.natCard_eq_pow_finrank (K := k) (V := riemannRochSpace C),
    ← Nat.card_congr (Equiv.optionSubtypeNe (0 : riemannRochSpace C)), Finite.card_option,
    ← Nat.card_congr e, ← Nat.card_congr (Equiv.sigmaFiberEquiv (toEffective hK C)),
    Nat.card_sigma]
  simp only [card_fiber_toEffective hK hex, sum_const, card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- If `χ` is nontrivial on the classes of degree zero, its series is a polynomial. -/
theorem coeff_series_eq_zero (hex : IsIntegrallyClosedIn k K) (χ : AddChar (Cl hK) ℂ)
    {c₀ : Cl hK} (hc₀ : Divisor.degreeClass hK c₀ = 0) (hχ : χ c₀ ≠ 1) :
    ∃ M : ℕ, ∀ m, M ≤ m → PowerSeries.coeff m (series hK χ) = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hK hex
  refine ⟨b.toNat, fun m hm => ?_⟩
  have hq : 0 < Nat.card kˣ := Nat.card_pos
  have hdeg : ∀ D : Divisor k K, Divisor.degree D = Divisor.degreeClass hK (cl hK D) :=
    fun D => (Divisor.degreeClass_divisorClass hK D).symm
  -- all classes of degree `m` contain the same number of effective divisors
  have hN : ∀ C C' : Divisor k K, Divisor.degree C = m → Divisor.degree C' = m →
      ((eff hK m).filter fun D => cl hK D = cl hK C).card =
        ((eff hK m).filter fun D => cl hK D = cl hK C').card := by
    have h1 : ∀ C : Divisor k K, Divisor.degree C = m →
        ((eff hK m).filter fun D => cl hK D = cl hK C).card =
          Nat.card {D : Divisor k K // 0 ≤ D ∧ cl hK D = cl hK C} := fun C hC => by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun D => ?_)
      rw [mem_filter, mem_eff]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rw [hdeg, h.2, ← hdeg, hC]
    intro C C' hC hC'
    rw [h1 C hC, h1 C' hC']
    have h2 := card_effective hK hex C
    have h3 := card_effective hK hex C'
    have h4 : Divisor.dim C = Divisor.dim C' := by
      have := hb C (by omega)
      have := hb C' (by omega)
      omega
    rw [h4] at h2
    exact Nat.eq_of_mul_eq_mul_right hq (by omega)
  have hfin : (Divisor.degreeClass hK ⁻¹' {(m : ℤ)}).Finite :=
    Divisor.finite_preimage_degreeClass_singleton hK (Divisor.finite_ker_degreeClass hK) m
  have hmaps : ∀ D ∈ eff hK m, cl hK D ∈ hfin.toFinset := fun D hD => by
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, ← hdeg, ((mem_eff hK).mp hD).2]
    rfl
  rw [series, PowerSeries.coeff_mk, ← sum_fiberwise_of_maps_to hmaps]
  rcases hfin.toFinset.eq_empty_or_nonempty with he | ⟨c₁, hc₁⟩
  · rw [he, sum_empty]
  obtain ⟨C₁, rfl⟩ := (Place.orderSystem hK).divisorClass_surjective c₁
  have hC₁ : Divisor.degree C₁ = m := by
    rw [hdeg]
    exact hfin.mem_toFinset.mp hc₁
  have hsum : ∑ c ∈ hfin.toFinset, ∑ D ∈ eff hK m with cl hK D = c, χ (cl hK D) =
      (((eff hK m).filter fun D => cl hK D = cl hK C₁).card : ℂ) *
        ∑ c ∈ hfin.toFinset, χ c := by
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨C, rfl⟩ := (Place.orderSystem hK).divisorClass_surjective c
    have hC : Divisor.degree C = m := by
      rw [hdeg]
      exact hfin.mem_toFinset.mp hc
    rw [sum_congr rfl (g := fun _ => χ (cl hK C)) fun D hD => by rw [(mem_filter.mp hD).2],
      sum_const, nsmul_eq_mul, hN C C₁ hC hC₁]
  have hz : χ c₀ * ∑ c ∈ hfin.toFinset, χ c = ∑ c ∈ hfin.toFinset, χ c := by
    rw [mul_sum]
    refine sum_bij' (fun c _ => c₀ + c) (fun c _ => -c₀ + c) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Set.Finite.mem_toFinset, Set.mem_preimage] at hc ⊢
      rw [map_add, hc₀, zero_add]
      exact hc
    · intro c hc
      rw [Set.Finite.mem_toFinset, Set.mem_preimage] at hc ⊢
      rw [map_add, map_neg, hc₀, neg_zero, zero_add]
      exact hc
    · exact fun c _ => neg_add_cancel_left _ _
    · exact fun c _ => add_neg_cancel_left _ _
    · exact fun c _ => (AddChar.map_add_eq_mul χ c₀ c).symm
  have hz' : (χ c₀ - 1) * ∑ c ∈ hfin.toFinset, χ c = 0 := by rw [sub_mul, hz, one_mul, sub_self]
  exact hsum.trans (by rw [(mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr hχ), mul_zero])

/-- A complex character of an abelian group that separates a point from a subgroup. -/
theorem exists_addChar {A : Type} [AddCommGroup A] (H : AddSubgroup A) {a : A} (ha : a ∉ H) :
    ∃ χ : AddChar A ℂ, (∀ h ∈ H, χ h = 1) ∧ χ a ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (QuotientAddGroup.mk a : A ⧸ H)) (by rwa [Ne, QuotientAddGroup.eq_zero_iff])
  let i : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
    QuotientAddGroup.map _ _ ((Rat.castHom ℝ).toAddMonoidHom) (by
      rw [AddSubgroup.zmultiples_le]
      exact ⟨1, by simp⟩)
  have hi : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x⟩ hx
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff ((Rat.castHom ℝ).toAddMonoidHom x)).mp hx
    refine (QuotientAddGroup.eq_zero_iff x).mpr ⟨n, ?_⟩
    have hn' : ((n : ℚ) : ℝ) = x := by simpa using hn
    simpa using (Rat.cast_injective hn' : (n : ℚ) = x)
  let χ : AddChar A ℂ :=
    { toFun x := (AddCircle.toCircle (i (c (QuotientAddGroup.mk x : A ⧸ H))) : ℂ)
      map_zero_eq_one' := by
        rw [QuotientAddGroup.mk_zero, map_zero, map_zero, AddCircle.toCircle_zero, Circle.coe_one]
      map_add_eq_mul' x y := by
        rw [QuotientAddGroup.mk_add, map_add, map_add, AddCircle.toCircle_add, Circle.coe_mul] }
  refine ⟨χ, fun h hh => ?_, fun h => hc (hi ?_)⟩
  · change (AddCircle.toCircle (i (c (QuotientAddGroup.mk h : A ⧸ H))) : ℂ) = 1
    rw [(QuotientAddGroup.eq_zero_iff h).mpr hh, map_zero, map_zero, AddCircle.toCircle_zero,
      Circle.coe_one]
  · rw [map_zero]
    refine AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_)
    rw [AddCircle.toCircle_zero, Circle.coe_one]
    exact h

open scoped ComplexOrder in
/-- A subgroup of the class group that contains `t [P]` for every place `P` and every `t` with
`n ∣ t deg P` contains all classes of degree zero. -/
theorem ker_degreeClass_le (hex : IsIntegrallyClosedIn k K) {n : ℕ} (hn : 0 < n)
    (H : AddSubgroup (Cl hK))
    (hH : ∀ (P : Place k K) (t : ℕ), n ∣ t * P.degree → t • cl hK (WeilDivisor.ofPoint P) ∈ H) :
    (Divisor.degreeClass hK).ker ≤ H := by
  intro c hc
  by_contra hcH
  obtain ⟨χ, hχ, hχc⟩ := exists_addChar H hcH
  obtain ⟨M, hM⟩ := coeff_series_eq_zero hK hex χ hc hχc
  have hP1 : ∀ m, 0 ≤ PowerSeries.coeff m (primeSeries hK 1) := fun m => by
    rw [primeSeries, PowerSeries.coeff_mk]
    exact sum_nonneg fun x _ => by simp
  refine not_eventually_zero_of_logDeriv (isLogDeriv hK χ) (isLogDeriv hK 1)
    (coeff_zero_series hK χ) (coeff_zero_series hK 1) hn (fun m hm => ?_) hP1 (fun B => ?_) M hM
  · rw [primeSeries, primeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine sum_congr rfl fun x hx => ?_
    have hx' := (mem_powers hK).mp hx
    rw [← AddChar.map_nsmul_eq_pow, hχ _ (hH x.1 x.2 (hx'.2 ▸ hm))]
    simp
  · obtain ⟨P⟩ := Place.nonempty hK
    have hP := P.one_le_degree_of_isFunctionField hK
    refine ⟨(B + 1) * n * P.degree, ?_, ⟨(B + 1) * P.degree, by ring⟩, ?_⟩
    · have : 1 ≤ n * P.degree := Nat.mul_pos hn hP
      nlinarith
    · rw [primeSeries, PowerSeries.coeff_mk]
      refine ne_of_gt (sum_pos' (fun x _ => by simp) ⟨(P, (B + 1) * n), ?_, ?_⟩)
      · exact (mem_powers hK).mpr ⟨Nat.mul_pos (Nat.succ_pos B) hn, rfl⟩
      · simpa using Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hP)

end ClassCharacter

end SectionConjecture.Standard.HasseNorm
