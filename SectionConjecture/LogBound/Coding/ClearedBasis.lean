import SectionConjecture.LogBound.Coding.FixedPair

/-!
# One fixed clearing integer for all basis interpolants

Proof-Bands §3 and pocode 135–162. The interpolation coefficients
are chosen over ℚ once. Put their denominators in a fixed multiplier
on all the columns, so no prime can enter the moving denominator.
-/

namespace SectionConjecture.LogBound.Coding.Components

noncomputable section

open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Integral representatives of any fixed finite family of rational
polynomials, with a single positive scale. -/
theorem clear_family {S ι : Type} [Fintype ι] (f : ι → MvPolynomial S ℚ) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, ∃ p : MvPolynomial S ℤ,
      map (algebraMap ℤ ℚ) p = C (a : ℚ) * f i := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    ((nonZeroDivisors ℤ).map (C (σ := S))) Finset.univ f
  obtain ⟨z, hz, he⟩ := b.property
  have hz' := nonZeroDivisors.ne_zero hz
  refine ⟨z.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr hz') _, fun i => ?_⟩
  obtain ⟨p, hp⟩ := hb i (Finset.mem_univ i)
  rw [Algebra.smul_def, ← he] at hp
  simp only [MvPolynomial.algebraMap_def, map_C] at hp
  refine ⟨C z * p, ?_⟩
  rw [map_mul, map_C, hp, ← mul_assoc, ← map_mul, ← map_mul, ← sq,
    ← Int.cast_natCast, Nat.cast_pow, Int.natCast_natAbs, sq_abs, eq_intCast]

end
end SectionConjecture.LogBound.Coding.Components
