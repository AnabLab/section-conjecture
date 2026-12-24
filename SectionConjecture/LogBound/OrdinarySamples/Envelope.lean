import SectionConjecture.LogBound.CostedLists.Envelope

/-!
# The fixed scalar charge for the entire ordinary list

The comparison in §17.3 fits the list budget for every loss parameter.
-/

namespace SectionConjecture.LogBound.OrdinarySamples

noncomputable section

open CostedLists

/-- An ordinary test with fixed cost needs only the two leading
constants of the row budget. This works at all admissible
exponents and does not use a positive power of the logarithm. -/
theorem scalar {k s U : ℝ} (env : Envelope) (hk : 1 ≤ k) (hs : s ≤ 1)
    (hu : U ≤ env.F * env.C ^ 2) : env.Scalar k s U := by
  have h0 := zero_lt_one.trans_le hk
  have ht : k ^ s ≤ k := (Real.rpow_le_rpow_of_exponent_le hk hs).trans_eq (Real.rpow_one k)
  have hn : 1 ≤ k / k ^ s := (one_le_div (by positivity)).mpr ht
  refine ⟨env.F, env.C, ⟨zero_le_one, env.one, zero_le_one.trans env.one, ?_, env.nonneg,
    ?_⟩, hu⟩
  · exact le_mul_of_one_le_right (zero_le_one.trans env.one) (one_le_pow₀ hn)
  · exact le_mul_of_one_le_right env.nonneg
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hk)))

end
end SectionConjecture.LogBound.OrdinarySamples
