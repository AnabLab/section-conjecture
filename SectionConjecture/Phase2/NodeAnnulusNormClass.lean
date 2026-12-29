import SectionConjecture.Phase2.NodeAnnulusDiscriminant
import SectionConjecture.Phase2.NodeAnnulusExpansion
import SectionConjecture.Phase2.NodeAnnulusNorm

/-!
# The torsion test on the outer half of a node annulus

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026).
The parameter itself works for the degree of the cyclic cover. For any other
prime, a polynomial norm identity with a specified expansion suffices.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {W : ValuationSubring L} {α η : K} {t z : L} {ℓ q : ℕ}

/-- Polynomial data over the constants for the norm construction on the
quadratic projection. Only a multiple of the desired prime is needed. -/
def HasOuterNorm (W : ValuationSubring L) (α η : K) (ℓ q : ℕ) : Prop :=
  ∃ (m d : ℕ) (P B H : K[X]), q ∣ m ∧ 1 < m ∧
    P * (P + (1 + X ^ ℓ) * B) + C α * X ^ ℓ * B ^ 2 = H ^ m ∧
    IsCoprime P B ∧ (P + (P + (1 + X ^ ℓ) * B)).natDegree ≤ d * m ∧
    H.natDegree = 2 * d ∧ H ≠ 0 ∧ OuterExpansion W α η P B

/-- The parameter has horizontal divisor divisible by the degree of the
cyclic cover. This treats that prime without using a norm identity. -/
theorem horizontal_power_parameter (D : IsCyclicCover W t z α η ℓ)
    {V : ValuationSubring L} (hc : ∀ c : K, algebraMap K L c ∈ V) :
    ∃ b ∈ K⟮t⟯⟮z⟯, V.valuation t = V.valuation b ^ ℓ := by
  have : V.valuation.IsTrivialOn K := .of_le_one _ fun c ↦ (V.valuation_le_one_iff _).mpr (hc c)
  have hα : V.valuation (algebraMap K L α) = 1 := Valuation.IsTrivialOn.eq_one α D.ne_zero
  rcases lt_trichotomy (V.valuation t) 1 with ht | ht | ht
  · refine ⟨z, IntermediateField.mem_adjoin_simple_self _ _, ?_⟩
    rw [← map_pow, D.pow_eq, map_div₀, map_mul,
      V.valuation.map_sub_eq_of_lt_right (ht.trans_eq (map_one V.valuation).symm),
      V.valuation.map_sub_eq_of_lt_right (ht.trans_eq hα.symm), map_one, hα, mul_one, div_one]
  · exact ⟨1, one_mem _, by rw [map_one, one_pow]; exact ht⟩
  · refine ⟨z, IntermediateField.mem_adjoin_simple_self _ _, ?_⟩
    rw [← map_pow, D.pow_eq, map_div₀, map_mul,
      V.valuation.map_sub_eq_of_lt_left ((map_one V.valuation).trans_lt ht),
      V.valuation.map_sub_eq_of_lt_left (hα.trans_lt ht),
      mul_div_cancel_right₀ _ (zero_lt_one.trans ht).ne']

/-- An outer norm yields a function in the two-coordinate field whose
horizontal values are powers and whose value in the outer half is `|t|`.
This is the algebraic criterion for §5, `prop:arbitrary-roots`. -/
theorem HasOuterNorm.exists_function [CharZero K] [IsAlgClosed K]
    (h : HasOuterNorm W α η ℓ q) (D : IsCyclicCover W t z α η ℓ) :
    ∃ g ∈ K⟮t⟯⟮z⟯,
      (∀ V : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ V) →
        ∃ b ∈ K⟮t⟯⟮z⟯, V.valuation g = V.valuation b ^ q) ∧
      ∀ V ∈ annulus W t z α η, V.valuation (algebraMap K L α) < V.valuation t ^ 2 →
        V.valuation g = V.valuation t := by
  obtain ⟨m, d, P, B, H, hm, hm', hn, hc, hd, hH, h0, he⟩ := h
  have h1 : α ≠ 1 := by
    rintro rfl
    simpa using D.lt_one
  have hcop := trace_coprime_of_norm D.prime.pos D.ne_zero h1 hm' hc hn
  have hz : z ∈ K⟮t⟯⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ _
  have ht : t ∈ K⟮t⟯⟮z⟯ := IntermediateField.algebraMap_mem K⟮t⟯⟮z⟯
    (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : K⟮t⟯)
  have hmem (Q : K[X]) : aeval z Q ∈ K⟮t⟯⟮z⟯ := by
    let Z := (K⟮t⟯⟮z⟯).restrictScalars K
    exact (show Algebra.adjoin K {z} ≤ Z.toSubalgebra from
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)) (aeval_mem_adjoin_singleton K z)
  refine ⟨_, add_mem (hmem P) (mul_mem ht (hmem B)), fun V hV ↦ ?_, fun V ↦ he.value D⟩
  obtain ⟨b, hb, hval⟩ := horizontal_power_of_norm D hV hn hcop hd hH h0
  obtain ⟨r, rfl⟩ := hm
  exact ⟨b ^ r, pow_mem hb _, by rw [hval, Nat.mul_comm, pow_mul, map_pow]⟩

end SectionConjecture.Phase2.NodeAnnulus
