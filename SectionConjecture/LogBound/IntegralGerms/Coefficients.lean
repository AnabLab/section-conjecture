import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors

/-!
# Integral series in the normalized variable

Lemma 21.5 (`lem:fixD`) and addendum Lemma 24 (`lem:integral`). Use
[S]'s bounds for rational binomial coefficients at the given absolute
value on ℂ. At an odd receiving prime the dyadic denominator has value
one, so every signed exponent is allowed.
-/

namespace SectionConjecture.LogBound.IntegralGerms

noncomputable section

open PowerSeries
open OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

variable {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)

/-- Taylor series with integral coefficients at the chosen finite place. -/
def integral : Subring ℂ⟦X⟧ where
  carrier := {f | ∀ i, v (coeff i f) ≤ 1}
  zero_mem' := by intro i; simp
  one_mem' := by
    intro i
    rw [coeff_one]
    split <;> simp
  neg_mem' hf i := by rw [map_neg, v.map_neg]; exact hf i
  add_mem' hf hg i := by
    rw [map_add]
    exact (hv _ _).trans (max_le (hf i) (hg i))
  mul_mem' {f g} hf hg i := by
    rw [coeff_mul]
    obtain ⟨p,_,hp⟩ := hv.finset_image_add
      (fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g) (Finset.antidiagonal i)
      (fun _ => map_zero_le v _)
    rw [map_mul] at hp
    exact hp.trans ((mul_le_of_le_one_left (v.nonneg _) (hf _)).trans (hg _))

/-- Read one coefficient of an integral germ. -/
theorem bound {f : ℂ⟦X⟧} (h : f ∈ integral hv) (i : ℕ) : v (coeff i f) ≤ 1 :=
  h i

/-- Constant terms can include any marked unit. -/
theorem constant {a : ℂ} (ha : v a ≤ 1) : C a ∈ integral hv := by
  intro i
  rw [coeff_C]
  split
  · exact ha
  · simp

variable {N : ℕ} [NeZero N] (hN : v N = 1)

include hN

/-- The unit denominator case of [S], `Radicals.finite_choose`. -/
theorem binomial (j : ℤ) :
    binomialSeries ℂ ((j : ℚ) / N) ∈ integral hv := by
  intro i
  rw [binomialSeries_coeff, Rat.smul_def, mul_one]
  simpa [hN] using finite_choose (N := N) hv j i

/-- The unshifted radical product over the sheets, as a series in
the small argument. No difference condition on the exponents is needed. -/
theorem cyclic {ζ : ℂ} (hζ : v ζ = 1) (j : ZMod N → ℤ) :
    cyclicRadicalProduct ζ j ∈ integral hv := by
  apply (integral hv).prod_mem
  intro b _ i
  rw [coeff_rescale, map_mul, map_pow, v.map_neg, map_pow, hζ, one_pow, one_pow, one_mul]
  exact bound hv (binomial hv hN (j b)) _

end
end SectionConjecture.LogBound.IntegralGerms
