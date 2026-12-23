import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Integral Taylor transport at an odd prime

Lemma 21.5 (`lem:fixD`), addendum Lemma 24. The cyclotomic
coefficients may be taken in any normed extension of ℚₚ. For the
binomial polynomials we use Mathlib's binomial ring structure on
ℤₚ and its compatibility with the inclusion into ℚₚ.
-/

namespace SectionConjecture.LogBound.Markings

namespace Integral

variable {p : ℕ} [Fact p.Prime]

/-- Every level in the tower has unit norm at the receiving prime. -/
theorem level (hp : Odd p) (l : ℕ) : ‖((2 ^ l : ℕ) : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_two_right.pow_right l)

/-- Addendum Lemma 24(a). Every summand of the spectral projector
has a unit coefficient before combining equal group elements. -/
theorem projector (hp : Odd p) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    {l : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ l)) (j i : ℕ) :
    ‖((2 ^ l : ℕ) : K)⁻¹ * ζ ^ (-((j * i : ℕ) : ℤ))‖ = 1 := by
  have hu : ‖ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by positivity : (2 : ℕ) ^ l ≠ 0)).mp
    rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow]
  have hN : ‖((2 ^ l : ℕ) : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', level hp]
  rw [norm_mul, norm_inv, norm_zpow, hu, hN, one_zpow, inv_one, one_mul]

/-- Addendum Lemma 24(b), including arbitrary p-adic integers. -/
theorem binomial {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖Ring.choose x n‖ ≤ 1 := by
  let a : ℤ_[p] := ⟨x, hx⟩
  change ‖Ring.choose (PadicInt.Coe.ringHom a) n‖ ≤ 1
  rw [← Ring.map_choose]
  exact PadicInt.norm_le_one _

/-- The exponents d/N of the Taylor terms need no additional
denominators at any order. -/
theorem dyadic (hp : Odd p) (d : ℤ) (l n : ℕ) :
    ‖Ring.choose ((d : ℚ_[p]) / ((2 ^ l : ℕ) : ℚ_[p])) n‖ ≤ 1 := by
  apply binomial
  rw [norm_div, level hp, div_one]
  exact Padic.norm_int_le_one d

/-- Addendum Lemma 24(c). Both directions of reexpansion work
between any two unit endpoints. -/
theorem reexpand {a b : ℚ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (i j : ℕ) :
    ‖(j.choose i : ℚ_[p]) * ((b - a) / a) ^ (j - i) * (b / a) ^ i‖ ≤ 1 := by
  have hsub : ‖b - a‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean b (-a)).trans (by rw [norm_neg, ha, hb, max_self])
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_div, norm_div, ha, hb,
    div_one, div_one, one_pow, mul_one]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hsub)).trans ?_
  simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p) (j.choose i : ℤ)

/-- The two junctions of Lemma 21.5, in both directions. -/
theorem endpoints (hp : Odd p) {a b : ℚ_[p]}
    (h : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (i j : ℕ) :
    ‖(j.choose i : ℚ_[p]) * ((b - a) / a) ^ (j - i) * (b / a) ^ i‖ ≤ 1 := by
  have h₂ : ‖(2 : ℚ_[p])‖ = 1 := by simpa using level hp 1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reexpand h₂ norm_one i j
  · exact reexpand norm_one h₂ i j

end Integral
end SectionConjecture.LogBound.Markings
