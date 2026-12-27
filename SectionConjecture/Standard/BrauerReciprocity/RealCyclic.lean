import SectionConjecture.Standard.BrauerReciprocity.Cyclotomic
import SectionConjecture.Ported.TauCeti.Algebra.CyclicCocycle
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Real invariant of a rational cyclic algebra

Milne, *Class Field Theory*, VII, Example 8.2 and Lemma 8.5. Restrict the carry
cocycle to complex conjugation and compare with the norm subgroup of the reals.
-/

namespace SectionConjecture.Standard.BrauerRat

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open TauCeti TauCeti.ClassFieldTheory groupCohomology
open scoped Classical

noncomputable section

private theorem complex_conj_order : orderOf Complex.conjAe = 2 := by
  rw [← Nat.card_zpowers, zpowers_conjAe_eq_top, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]

private theorem complex_conj_generates (c : ℂ ≃ₐ[ℝ] ℂ) : c ∈ Subgroup.zpowers Complex.conjAe := by
  rw [zpowers_conjAe_eq_top]
  exact Subgroup.mem_top _

section Comparison

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
  [Algebra E ℂ] [IsScalarTower ℚ E ℂ]

variable (E) in
private abbrev restrictReal : (ℂ ≃ₐ[ℝ] ℂ) →* (E ≃ₐ[ℚ] E) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom ℚ)

private theorem map_cyclicClass_real {g : E ≃ₐ[ℚ] E} (hg : ∀ τ, τ ∈ Subgroup.zpowers g)
    (b : ℚˣ) :
    groupCohomology.map (restrictReal E) (unitsBaseChangeHom ℚ E ℝ ℂ) 2
        (TauCeti.cyclicClass hg (Additive.ofMul b)) =
      TauCeti.cyclicClass complex_conj_generates
        (Additive.ofMul (if restrictReal E Complex.conjAe = 1 then 1 else
          Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) b)) := by
  classical
  have hpos : 0 < orderOf g := orderOf_pos g
  have hex (τ : E ≃ₐ[ℚ] E) : ∃ k < orderOf g, g ^ k = τ := by
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg τ))
    exact ⟨k, Finset.mem_range.mp hk, hk'⟩
  have hone (τ : E ≃ₐ[ℚ] E) : cyclicCocycle hg b (1, τ) = 1 ∧ cyclicCocycle hg b (τ, 1) = 1 := by
    obtain ⟨k, hk, rfl⟩ := hex τ
    exact ⟨by simpa [not_le.mpr hk] using cyclicCocycle_pow hg b hpos hk,
      by simpa [not_le.mpr hk] using cyclicCocycle_pow hg b hk hpos⟩
  obtain ⟨k, hk, hpow⟩ := hex (restrictReal E Complex.conjAe)
  have hdiv : orderOf g ∣ k + k := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [show k + k = k * 2 by omega, pow_mul, hpow, ← map_pow, ← complex_conj_order,
      pow_orderOf_eq_one, map_one]
  have hcarry : orderOf g ≤ k + k ↔ restrictReal E Complex.conjAe ≠ 1 := by
    constructor
    · intro h h1
      have hd : orderOf g ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (hpow.trans h1)
      have hk0 : k = 0 := by
        by_contra hk0
        exact (not_le_of_gt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd)
      omega
    · intro h
      have hk0 : k ≠ 0 := fun h0 ↦ h (by simpa [h0] using hpow.symm)
      exact Nat.le_of_dvd (by omega) hdiv
  have hcoeff : Units.map (algebraMap E ℂ : E →* ℂ)
      (Units.map (algebraMap ℚ E : ℚ →* E) b) =
      Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (Units.map (algebraMap ℚ ℝ : ℚ →* ℝ) b) := by
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_coe, ← IsScalarTower.algebraMap_apply]
  rw [← H2π_cyclicCocycle hg, H2π_comp_map_apply]
  apply H2π_eq_cyclicClass complex_conj_generates
  intro i j hi hj
  change Units.map (algebraMap E ℂ : E →* ℂ)
      (cyclicCocycle hg b
        (restrictReal E (Complex.conjAe ^ i), restrictReal E (Complex.conjAe ^ j))) = _
  rw [complex_conj_order] at hi hj ⊢
  interval_cases i <;> interval_cases j
  · simp only [pow_zero, map_one, (hone 1).1, ite_eq_right (by decide : ¬2 ≤ 0 + 0)]
  · simp only [pow_zero, pow_one, map_one, (hone (restrictReal E Complex.conjAe)).1,
      ite_eq_right (by decide : ¬2 ≤ 0 + 1)]
  · simp only [pow_zero, pow_one, map_one, (hone (restrictReal E Complex.conjAe)).2,
      ite_eq_right (by decide : ¬2 ≤ 1 + 0)]
  · simp only [pow_one, ite_eq_left (by decide : 2 ≤ 1 + 1)]
    rw [← hpow, cyclicCocycle_pow hg b hk hk, hpow]
    by_cases h : restrictReal E Complex.conjAe = 1
    · simp only [ite_eq_right (fun hs ↦ hcarry.mp hs h), ite_eq_left h, map_one]
    · simpa only [ite_eq_left (hcarry.mpr h), ite_eq_right h] using hcoeff

end Comparison

/-- A cyclic Brauer class with positive rational parameter has zero real invariant. -/
theorem realInv_of_positive {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (σ : E →ₐ[ℚ] SeparableClosure ℚ) {g : E ≃ₐ[ℚ] E}
    (hg : ∀ τ, τ ∈ Subgroup.zpowers g) (b : ℚˣ) (hb : 0 < (b : ℚ)) :
    realInv (brBaseChange ℚ ℝ (relBrInfl ℚ E σ (TauCeti.cyclicClass hg (Additive.ofMul b)))) = 0 := by
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra E ℂ := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let σ' : ℂ →ₐ[ℝ] SeparableClosure ℝ := (IsSepClosure.equiv ℝ ℂ (SeparableClosure ℝ)).toAlgHom
  rw [brBaseChange_relBrInfl ℚ ℝ E ℂ σ σ', map_cyclicClass_real hg b]
  rw [show TauCeti.cyclicClass complex_conj_generates (Additive.ofMul _) = 0 from
    (cyclicClass_eq_zero_iff complex_conj_generates).mpr (by
      rw [normGroup_real_complex, Units.mem_posSubgroup]
      split_ifs
      · simp
      · simpa using (by exact_mod_cast hb : 0 < ((b : ℚ) : ℝ)))]
  simp

/-- The real invariant of the cyclic class of a rational prime is zero. -/
theorem realInv_prime {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (σ : E →ₐ[ℚ] SeparableClosure ℚ) {g : E ≃ₐ[ℚ] E}
    (hg : ∀ τ, τ ∈ Subgroup.zpowers g) (p : Nat.Primes) :
    realInv (brBaseChange ℚ ℝ (relBrInfl ℚ E σ
      (TauCeti.cyclicClass hg (Additive.ofMul (primeUnit p))))) = 0 :=
  realInv_of_positive σ hg (primeUnit p) (by
    change (0 : ℚ) < p.val
    exact_mod_cast p.property.pos)

/-- The real invariant of the cyclic class of `-1` is nonzero exactly when complex conjugation
acts nontrivially on the extension. -/
theorem realInv_neg_one {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (σ : E →ₐ[ℚ] SeparableClosure ℚ) {g : E ≃ₐ[ℚ] E}
    (hg : ∀ τ, τ ∈ Subgroup.zpowers g) (ι : SeparableClosure ℚ →ₐ[ℚ] ℂ)
    (τ : AbsoluteGaloisGroup ℚ) (hτ : ∀ x, ι (τ x) = star (ι x)) :
    realInv (brBaseChange ℚ ℝ (relBrInfl ℚ E σ
      (TauCeti.cyclicClass hg (Additive.ofMul (-1))))) =
      if σ.restrictNormalHom τ = 1 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  let e : E →ₐ[ℚ] ℂ := ι.comp σ
  let : Algebra E ℂ := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let σ' : ℂ →ₐ[ℝ] SeparableClosure ℝ := (IsSepClosure.equiv ℝ ℂ (SeparableClosure ℝ)).toAlgHom
  have hres : restrictReal E Complex.conjAe = σ.restrictNormalHom τ := by
    symm
    apply σ.restrictNormalHom_eq_iff.mpr
    intro x
    apply ι.injective
    change ι (τ (σ x)) = ι (σ (restrictReal E Complex.conjAe x))
    rw [hτ]
    exact (AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) E x).symm
  rw [brBaseChange_relBrInfl ℚ ℝ E ℂ σ σ', map_cyclicClass_real hg, hres]
  split_ifs with h
  · have hone : Additive.ofMul (1 : ℝˣ) = (0 : Additive ℝˣ) := rfl
    rw [hone, map_zero, map_zero, map_zero]
  · rw [realInv_apply, ite_eq_right]
    intro hz
    have hz' := (relBrInfl_injective ℝ ℂ σ') (hz.trans (map_zero _).symm)
    have hp := (cyclicClass_eq_zero_iff complex_conj_generates).mp hz'
    rw [normGroup_real_complex, Units.mem_posSubgroup] at hp
    norm_num at hp

end

/-- Complex conjugation acts on every finite cyclotomic level by inversion. -/
theorem cycMod_conj (N : ℕ) [NeZero N] (τ : AbsoluteGaloisGroup ℚ)
    (ι : SeparableClosure ℚ →ₐ[ℚ] ℂ)
    (hτ : ∀ x, ι (τ x) = star (ι x)) : cycMod N τ = -1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  apply Units.ext
  symm
  apply modularCyclotomicCharacter.unique (SeparableClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) n.succ) τ.toRingEquiv
  intro t ht
  rw [show ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ) = -1 from rfl, ZMod.val_neg_one]
  have hpow : t ^ n = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_succ] using (mem_rootsOfUnity n.succ t).1 ht
  rw [← Units.val_pow_eq_pow_val, hpow]
  apply ι.injective
  change ι (τ (t : SeparableClosure ℚ)) = ι (↑(t⁻¹) : SeparableClosure ℚ)
  let u := Units.map ι.toMonoidHom t
  have hu : u ∈ rootsOfUnity n.succ ℂ := by
    apply (mem_rootsOfUnity n.succ u).2
    rw [← map_pow, (mem_rootsOfUnity n.succ t).1 ht, map_one]
  rw [hτ]
  exact Complex.conj_rootsOfUnity hu

/-- The expanded cyclic character at complex conjugation is the sum of the sign terms. -/
theorem generatorCharacter_conj {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] {σ : E →ₐ[ℚ] SeparableClosure ℚ} {g : E ≃ₐ[ℚ] E}
    {hg : ∀ x, x ∈ Subgroup.zpowers g} (c : Expansion σ hg)
    (τ : AbsoluteGaloisGroup ℚ) (ι : SeparableClosure ℚ →ₐ[ℚ] ℂ)
    (hτ : ∀ x, ι (τ x) = star (ι x)) :
    generatorCharacter hg (.ofMul (σ.restrictNormalHom τ)) = ∑ p ∈ c.S, signTerm c p := by
  rw [c.eq_sum τ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [cycMod_conj _ τ ι hτ]
  rfl

/-- Complex conjugation restricts to the rational separable closure along any complex embedding. -/
theorem exists_complex_conjugation (ι : SeparableClosure ℚ →ₐ[ℚ] ℂ) :
    ∃ τ : AbsoluteGaloisGroup ℚ, ∀ x, ι (τ x) = star (ι x) := by
  refine ⟨ι.restrictNormalHom (Complex.conjAe.restrictScalars ℚ), fun x ↦ ?_⟩
  exact ι.restrictNormalHom_commutes (Complex.conjAe.restrictScalars ℚ) x

noncomputable section

local notation "T" => AddCircle (1 : ℚ)

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (σ : E →ₐ[ℚ] SeparableClosure ℚ) {g : E ≃ₐ[ℚ] E} (hg : ∀ τ, τ ∈ Subgroup.zpowers g)

omit [IsGalois ℚ E] in
open scoped Classical in
/-- An involution maps to the class of one half unless it is trivial. -/
theorem generatorCharacter_of_sq_eq_one (t : E ≃ₐ[ℚ] E) (ht : t ^ 2 = 1) :
    generatorCharacter hg (.ofMul t) =
      if t = 1 then 0 else ((1/2 : ℚ) : T) := by
  classical
  by_cases h : t = 1
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg t))
  have hk' := Finset.mem_range.mp hk
  have hd : orderOf g ∣ k * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, ht])
  have hk₀ : k ≠ 0 := by rintro rfl; exact h (pow_zero _)
  have he : k * 2 = orderOf g := by
    obtain ⟨l, hl⟩ := hd
    by_cases h₁ : l ≤ 1
    · interval_cases l <;> simp_all
    have := Nat.mul_le_mul_left (orderOf g) (show 2 ≤ l by omega)
    omega
  have hχ : generatorCharacter hg (.ofMul g) = ((1 / orderOf g : ℚ) : T) := by
    simp [generatorCharacter, monoidHomOfForallMemZpowers_apply_gen]
  rw [ofMul_pow, map_nsmul, hχ]
  change ((↑(k • (1 / (orderOf g : ℚ))) : T)) = _
  congr 1
  rw [nsmul_eq_mul, ← he]
  push_cast
  field_simp

variable {σ hg} (c : Expansion σ hg)

set_option maxRecDepth 2500 in
/-- Complex conjugation has order at most two. The sign of a negative rational
therefore gives precisely the real invariant. -/
theorem infiniteInv_neg_one :
    infiniteInv (cyclicBr σ hg (.ofMul (-1))) = ∑ p ∈ c.S, signTerm c p := by
  let ι : SeparableClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨τ, hτ⟩ := exists_complex_conjugation ι
  have ht : (σ.restrictNormalHom τ) ^ 2 = 1 := by
    rw [← map_pow, show τ ^ 2 = 1 by
      apply AlgEquiv.ext
      intro x
      apply ι.injective
      rw [sq]
      change ι (τ (τ x)) = ι x
      rw [hτ, hτ, star_star], map_one]
  rw [← generatorCharacter_conj c τ ι hτ, generatorCharacter_of_sq_eq_one hg _ ht]
  exact realInv_neg_one σ hg ι τ hτ

end

end SectionConjecture.Standard.BrauerRat
