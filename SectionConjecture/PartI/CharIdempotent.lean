import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Multiplication of unnormalized character projectors

In draft §5, the projector for a set of retained characters is the sum
of their character idempotents. Clearing the common denominator gives
a group algebra element whose square is the group order times itself.
The Galois action on characters is by unit powers, so a stable set
has an integral numerator for its projector in the group ring.
-/

namespace SectionConjecture.PartI

noncomputable section

section Orthogonality

open scoped BigOperators

variable {T K : Type*} [Group T] [Fintype T] [Field K]

open Classical in
/-- The character ratio has sum zero for distinct characters. For equal
characters the sum is the order of the group. -/
theorem sum_character_ratio (χ ψ : T →* Kˣ) :
    (∑ t : T, ((χ t : K)⁻¹ * (ψ t : K))) = if χ = ψ then (Fintype.card T : K) else 0 := by
  by_cases hχ : χ = ψ
  · subst ψ
    simp [Units.ne_zero]
  let c : AddChar (Additive T) K :=
    AddChar.toMonoidHomEquiv.symm ((Units.coeHom K).comp (χ⁻¹ * ψ))
  have hc_eval (t : T) : c (Additive.ofMul t) = ((χ t : K)⁻¹ * (ψ t : K)) := by
    change ((χ t)⁻¹ * ψ t : Kˣ).val = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have hc : c ≠ 0 := by
    intro h
    apply hχ
    apply MonoidHom.ext
    intro t
    apply Units.val_injective
    have h₁ : ((χ t : K)⁻¹ * (ψ t : K)) = 1 := by rw [← hc_eval t, h, AddChar.zero_apply]
    have h₂ := eq_inv_of_mul_eq_one_right h₁
    rw [inv_inv] at h₂
    exact h₂.symm
  have hsum : (∑ t : T, ((χ t : K)⁻¹ * (ψ t : K))) = ∑ a : Additive T, c a :=
    Fintype.sum_equiv Additive.ofMul _ _ fun t ↦ (hc_eval t).symm
  rw [hsum, AddChar.sum_eq_ite]
  simp [hc, hχ]

/-- The projector associated to a character, multiplied by the group order. -/
def unnormalizedCharacterIdempotent (χ : T →* Kˣ) : MonoidAlgebra K T :=
  ∑ t : T, MonoidAlgebra.single t ((χ t : K)⁻¹)

@[simp]
theorem coeff_unnormalizedCharacterIdempotent (χ : T →* Kˣ) (t : T) :
    (unnormalizedCharacterIdempotent χ).coeff t = (χ t : K)⁻¹ := by
  classical
  simp [unnormalizedCharacterIdempotent, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

private theorem single_mul_unnormalizedCharacterIdempotent (χ : T →* Kˣ) (t : T) (a : K) :
    MonoidAlgebra.single t a * unnormalizedCharacterIdempotent χ =
      (a * (χ t : K)) • unnormalizedCharacterIdempotent χ := by
  ext g
  simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply,
    coeff_unnormalizedCharacterIdempotent, smul_eq_mul, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv]
  ac_rfl

open Classical in
/-- Distinct character projectors are orthogonal. The square of one unnormalized
projector is the group order times that projector. -/
theorem unnormalizedCharacterIdempotent_mul (χ ψ : T →* Kˣ) :
    unnormalizedCharacterIdempotent χ * unnormalizedCharacterIdempotent ψ =
      if χ = ψ then Fintype.card T • unnormalizedCharacterIdempotent χ else 0 := by
  conv_lhs => rw [unnormalizedCharacterIdempotent, Finset.sum_mul]
  simp_rw [single_mul_unnormalizedCharacterIdempotent]
  rw [← Finset.sum_smul, sum_character_ratio]
  split_ifs with h
  · rw [h, Nat.cast_smul_eq_nsmul]
  · rw [zero_smul]

/-- The integral scaling identity for the sum of a set of retained character
projectors in draft §5. -/
theorem sum_unnormalizedCharacterIdempotents_mul_self (r : Finset (T →* Kˣ)) :
    (∑ χ ∈ r, ∑ t : T, MonoidAlgebra.single t ((χ t : K)⁻¹)) *
      (∑ χ ∈ r, ∑ t : T, MonoidAlgebra.single t ((χ t : K)⁻¹)) =
      (Fintype.card T : ℤ) • (∑ χ ∈ r, ∑ t : T, MonoidAlgebra.single t ((χ t : K)⁻¹)) := by
  classical
  change (∑ χ ∈ r, unnormalizedCharacterIdempotent χ) *
    (∑ χ ∈ r, unnormalizedCharacterIdempotent χ) =
      (Fintype.card T : ℤ) • (∑ χ ∈ r, unnormalizedCharacterIdempotent χ)
  rw [Finset.sum_mul, natCast_zsmul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Finset.mul_sum]
  simp only [unnormalizedCharacterIdempotent_mul, Finset.sum_ite_eq, hχ, ite_true]

end Orthogonality

/-- At each finite tower level, a Galois automorphism acts on all character
values by a single unit power modulo the group exponent (draft §5). -/
theorem exists_unit_pow_characters {T : Type*} [CommGroup T] [Fintype T]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ u : (ZMod (Monoid.exponent T))ˣ, ∀ (χ : T →* (AlgebraicClosure ℚ)ˣ) (t : T),
      σ (χ t : AlgebraicClosure ℚ) = (χ t : AlgebraicClosure ℚ) ^ u.val.val := by
  let n := Monoid.exponent T
  let : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hn := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) n
  refine ⟨modularCyclotomicCharacter (AlgebraicClosure ℚ) hn σ.toRingEquiv, fun χ t ↦ ?_⟩
  have ht : χ t ∈ rootsOfUnity n (AlgebraicClosure ℚ) :=
    (mem_rootsOfUnity n (χ t)).mpr (by
      change χ t ^ Monoid.exponent T = 1
      rw [← map_pow, Monoid.pow_exponent_eq_one, map_one])
  exact modularCyclotomicCharacter.spec (AlgebraicClosure ℚ) hn σ.toRingEquiv ht

/-- A Galois-invariant coefficient of the numerator of a sum of character
idempotents is an integer. This is the integrality step for the retained
characters in draft §5 (`sec:metrotower`). -/
theorem exists_int_character_sum_of_fixed {T : Type*} [CommGroup T] [Fintype T]
    (r : Finset (T →* (AlgebraicClosure ℚ)ˣ)) (t : T)
    (h : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      σ (∑ χ ∈ r, (χ t : AlgebraicClosure ℚ)⁻¹) = ∑ χ ∈ r, (χ t : AlgebraicClosure ℚ)⁻¹) :
    ∃ z : ℤ, (z : AlgebraicClosure ℚ) = ∑ χ ∈ r, (χ t : AlgebraicClosure ℚ)⁻¹ := by
  let c : AlgebraicClosure ℚ := ∑ χ ∈ r, (χ t : AlgebraicClosure ℚ)⁻¹
  have hc : IsIntegral ℤ c := by
    refine IsIntegral.sum _ fun χ _ ↦ IsIntegral.of_pow (n := Fintype.card T) Fintype.card_pos ?_
    have hp : (χ t : AlgebraicClosure ℚ) ^ Fintype.card T = 1 := by
      have he : χ t ^ Fintype.card T = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
      exact congrArg Units.val he
    rw [inv_pow, hp, inv_one]
    exact isIntegral_one
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) c).mpr h
  have hqint : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := AlgebraicClosure ℚ)).mp
    (show IsIntegral ℤ (algebraMap ℚ (AlgebraicClosure ℚ) q) from hq.symm ▸ hc)
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hqint
  refine ⟨z, ?_⟩
  calc
    (z : AlgebraicClosure ℚ) = algebraMap ℚ (AlgebraicClosure ℚ) (algebraMap ℤ ℚ z) := by simp
    _ = c := by rw [hz, hq]

open MonoidAlgebra

local notation "C" => AlgebraicClosure ℚ

variable {T : Type*} [CommGroup T] [Fintype T]

/-- Stability of the selected characters under unit powers at a finite level
(draft §5, construction of the factors `F_n`). -/
def UnitPowerStable (R : Set (T →* Cˣ)) : Prop :=
  ∀ (u : (ZMod (Monoid.exponent T))ˣ) ⦃χ : T →* Cˣ⦄, χ ∈ R → χ ^ u.val.val ∈ R

variable (R : Set (T →* Cˣ))

/-- The selected characters are permuted by every Galois automorphism. -/
theorem UnitPowerStable.fixed_sum (hR : UnitPowerStable R) (t : T)
    (σ : C ≃ₐ[ℚ] C)
    (hu : ∃ u : (ZMod (Monoid.exponent T))ˣ, ∀ (χ : T →* Cˣ) (t : T),
      σ (χ t : C) = (χ t : C) ^ u.val.val) :
    σ (∑ χ ∈ R.toFinite.toFinset, (χ t : C)⁻¹) =
      ∑ χ ∈ R.toFinite.toFinset, (χ t : C)⁻¹ := by
  classical
  obtain ⟨u, hu⟩ := hu
  let f : (T →* Cˣ) → (T →* Cˣ) := fun χ ↦ χ ^ u.val.val
  have hf (χ : T →* Cˣ) (x : T) : (f χ x : C) = σ (χ x : C) := by
    simp [f, hu]
  have hi : Function.Injective f := by
    intro χ ψ h
    ext x
    apply σ.injective
    rw [← hf, ← hf, h]
  let r := R.toFinite.toFinset
  have hr : r.image f = r := by
    apply Finset.eq_of_subset_of_card_le
    · intro ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hψ
      exact R.toFinite.mem_toFinset.mpr (hR u (R.toFinite.mem_toFinset.mp hχ))
    · exact (Finset.card_image_of_injective r hi).ge
  rw [map_sum]
  calc
    _ = ∑ χ ∈ r.image f, (χ t : C)⁻¹ := by
      rw [Finset.sum_image hi.injOn]
      simp only [hf, map_inv₀, r]
    _ = _ := by rw [hr]

/-- Extension of coefficients sends the integral numerator to the sum of the
unnormalized character idempotents. -/
private theorem map_char_sum {r : Finset (T →* Cˣ)} (z : T → ℤ)
    (hz : ∀ t, (z t : C) = ∑ χ ∈ r, (χ t : C)⁻¹) :
    mapRingHom T (Int.castRingHom C) (∑ t : T, single t (z t)) =
      ∑ χ ∈ r, ∑ t : T, single t (χ t : C)⁻¹ := by
  rw [map_sum, Finset.sum_comm (s := r)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mapRingHom_single, Int.coe_castRingHom, hz]
  exact map_sum (singleAddHom t) _ _

private theorem mul_eq_smul_of_map (x : MonoidAlgebra ℤ T)
    (h : let e := mapRingHom T (Int.castRingHom C) x
         e * e = (Fintype.card T : ℤ) • e) :
    x * x = (Fintype.card T : ℤ) • x := by
  have hi : Function.Injective (mapRingHom T (Int.castRingHom C)) :=
    MonoidAlgebra.map_injective (Int.castRingHom C).toAddMonoidHom Int.cast_injective
  apply hi
  rw [map_mul, map_zsmul]
  exact h

/-- Each coefficient of the numerator for a unit-power stable set of
characters is an integer (draft §5, construction of `F_n`). -/
theorem exists_int_character_sum (hR : UnitPowerStable R) (t : T) :
    ∃ z : ℤ, (z : C) = ∑ χ ∈ R.toFinite.toFinset, (χ t : C)⁻¹ := by
  apply exists_int_character_sum_of_fixed
  intro σ
  exact UnitPowerStable.fixed_sum R hR t σ (exists_unit_pow_characters σ)

/-- The integral numerator `|T| e_R` of the projector onto the retained
characters, as in draft §5. This includes the empty set of characters. -/
def charIdempotentNum (hR : UnitPowerStable R) : MonoidAlgebra ℤ T :=
  ∑ t : T, single t (exists_int_character_sum R hR t).choose

/-- After extension of scalars the numerator is the sum of the unnormalized
character idempotents. -/
theorem map_charIdempotentNum (hR : UnitPowerStable R) :
    mapRingHom T (Int.castRingHom C) (charIdempotentNum R hR) =
      ∑ χ ∈ R.toFinite.toFinset, ∑ t : T, single t (χ t : C)⁻¹ :=
  map_char_sum _ fun t ↦ (exists_int_character_sum R hR t).choose_spec

/-- The integral numerator squares to the group order times itself.
Dividing by the group order gives the projector used to define `F_n` in §5. -/
theorem charIdempotentNum_mul_self (hR : UnitPowerStable R) :
    charIdempotentNum R hR * charIdempotentNum R hR =
      (Fintype.card T : ℤ) • charIdempotentNum R hR := by
  apply mul_eq_smul_of_map
  dsimp only
  rw [map_charIdempotentNum]
  exact sum_unnormalizedCharacterIdempotents_mul_self _

end

end SectionConjecture.PartI
