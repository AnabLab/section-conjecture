import SectionConjecture.LogBound.MovingGates.TimeSlope
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# One selected place for the time parameter

Trperiod 766–777. Take a generator of a principal power of the
ideal of integers of norm less than one at the chosen place.
A finite embedding contracting this generator contracts every
element of the chosen ideal, including p.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {v : Emb qbar} {p : Nat.Primes}

omit [NumberField F] in
private theorem int_le (hv : v.base ≠ none) (x : 𝓞 F) :
    v.abv (φ x) ≤ 1 :=
  (Emb.isIntegral_iff _).mp ((RingOfIntegers.isIntegral_coe x).map φ.toIntAlgHom) v hv

/-- The ideal of the chosen finite place in the ring of integers of F. -/
def selected (hv : v.base ≠ none) : Ideal (𝓞 F) where
  carrier := {x | v.abv (φ x) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v.abv (φ (↑(x + y : 𝓞 F) : F)) < 1
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_add]
    exact (v.isNonarchimedean hv ..).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change v.abv (φ (↑(x * y : 𝓞 F) : F)) < 1
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (int_le φ hv x)).trans_lt hy

theorem prime_lt (hp : v.base = some p) : v.abv (p.val : qbar) < 1 := by
  rw [abv_nat hp p.property.pos, p.property.factorization_self, pow_one]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)

private theorem generator {I : Ideal (𝓞 F)} (hi : I ≠ 0) :
    ∃ (n : ℕ) (t : 𝓞 F), 0 < n ∧ t ≠ 0 ∧ t ∈ I ∧ ∀ x ∈ I, t ∣ x ^ n := by
  let n := Fintype.card (ClassGroup (𝓞 F))
  have hn : 0 < n := Fintype.card_pos
  have hI : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero hi
  have h : (I ^ n).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI n)]
    change ClassGroup.mk0 ((⟨I, hI⟩ : (Ideal (𝓞 F))⁰) ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  let t := Submodule.IsPrincipal.generator (I ^ n)
  have he : Ideal.span {t} = I ^ n := Ideal.span_singleton_generator _
  refine ⟨n, t, hn, ?_, ?_, fun x hx => ?_⟩
  · intro ht
    rw [ht, Ideal.span_singleton_eq_bot.mpr rfl] at he
    exact pow_ne_zero n hi he.symm
  · exact (Ideal.pow_le_self hn.ne') (he ▸ Ideal.mem_span_singleton_self t)
  · exact Ideal.mem_span_singleton.mp (he.symm ▸ Ideal.pow_mem_pow hx n)

/-- The selected prime power gives a nonzero algebraic integer.
Every other contracting embedding induces the same prime on F. -/
theorem selected_parameter (hp : v.base = some p) :
    ∃ θ : F, θ ≠ 0 ∧ IsIntegral ℤ θ ∧ v.abv (φ θ) < 1 ∧
      ∀ o : Emb qbar, o.base ≠ none → o.abv (φ θ) < 1 →
        o.base = some p ∧ ∀ x : 𝓞 F, v.abv (φ x) < 1 → o.abv (φ x) < 1 := by
  have hv : v.base ≠ none := by simp [hp]
  have hm : (p.val : 𝓞 F) ∈ selected φ hv := by
    change v.abv (φ (algebraMap (𝓞 F) F _)) < 1
    rw [map_natCast, map_natCast]
    exact prime_lt hp
  have hi : selected φ hv ≠ 0 := by
    intro h
    rw [h] at hm
    exact Nat.cast_ne_zero.mpr p.property.ne_zero (show (p.val : 𝓞 F) = 0 from hm)
  obtain ⟨n, t, hn, ht, hmem, hd⟩ := generator hi
  refine ⟨t, mt RingOfIntegers.coe_eq_zero_iff.mp ht, t.isIntegral_coe, hmem, ?_⟩
  intro o ho hθ
  have h (x : 𝓞 F) (hx : x ∈ selected φ hv) : o.abv (φ x) < 1 := by
    obtain ⟨y, hy⟩ := hd x hx
    have he := congrArg (φ.comp (algebraMap (𝓞 F) F)) hy
    rw [map_pow, map_mul] at he
    have hh : o.abv (φ x) ^ n < 1 := by
      rw [← map_pow]
      change o.abv ((φ.comp (algebraMap (𝓞 F) F)) x ^ n) < 1
      rw [he, map_mul]
      exact (mul_le_of_le_one_right (o.abv.nonneg _) (int_le φ ho y)).trans_lt hθ
    exact lt_of_not_ge fun hle => not_lt_of_ge (one_le_pow₀ hle) hh
  refine ⟨?_, h⟩
  have hlt := h _ hm
  rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast] at hlt
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp ho
  by_contra hne
  have hpq : ¬q.val ∣ p.val := by
    intro hdiv
    have he : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hdiv)
    exact hne (he ▸ hq)
  rw [abv_nat hq p.property.pos, Nat.factorization_eq_zero_of_not_dvd hpq, pow_zero, inv_one] at hlt
  exact lt_irrefl _ hlt

end
end SectionConjecture.LogBound.MovingGates.Radial
