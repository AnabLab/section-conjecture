import SectionConjecture.LogBound.SeedCategory.ChartTread

/-!
# Ordinary chart polynomials over the fixed field

Trmark 95–111. The packet lift tests each element of one rational
basis of the detector field. Compute at any internal tuple.
-/
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Transport Period Nonstandard

/-! The rational values below follow the private `nat_value`, `int_value` and `rat_value`
of `SeedCategory/CoefficientLift.lean`. -/

private theorem nat_value (n : ℕ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((n : ℕ) : ℂ) : ★ ℂ) = (n : ★ ℂ) := by
  induction n with
  | zero =>
    eventually M =>
    intro _
    transfer
    simp
  | succ n ih =>
    eventually M =>
    intro _
    conv_rhs => rw [Nat.cast_succ, ← ‡ih]
    transfer
    simp

private theorem int_value (n : ℤ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((n : ℤ) : ℂ) : ★ ℂ) = (n : ★ ℂ) := by
  cases n with
  | ofNat n =>
    eventually M =>
    intro _
    change _ = ((n : ℤ) : ★ ℂ)
    conv_rhs => rw [Int.cast_natCast, ← ‡(nat_value n)]
    transfer
    simp
  | negSucc n =>
    eventually M =>
    intro _
    conv_rhs => rw [Int.cast_negSucc, ← ‡(nat_value (n+1))]
    transfer
    simp

private theorem rat_value (q : ℚ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((q : ℚ) : ℂ) : ★ ℂ) = (q : ★ ℂ) := by
  eventually M =>
  intro _
  conv_rhs => rw [Rat.cast_def, ← ‡(int_value q.num), ← ‡(nat_value q.den)]
  transfer
  exact Rat.cast_def q

/-- A fixed finite rational combination of standard numbers is read termwise. -/
private theorem combination_value {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → ℂ) :
    ∀ᵂ M, ∀ [BaseArith M],
      ∑ b ∈ s, (c b : ★ ℂ) * ✧(v b) = ✧(∑ b ∈ s, (c b : ℂ) * v b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    eventually M =>
    intro _
    rw [Finset.sum_empty]
    transfer
    simp
  | insert d s hd ih =>
    eventually M =>
    intro _
    rw [Finset.sum_insert hd, ‡ih, ← ‡(rat_value (c d))]
    transfer
    simp [Finset.sum_insert hd]

theorem basis_evaluate {I : Type} {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] (q : MvPolynomial I E) :
    ∀ᵂ M, ∀ [BaseArith M] (χ : E →+* ★ℂ) (x : ★(I → ℂ)),
      (∀ b, χ (Module.finBasis ℚ E b) = ☆(algebraMap E ℂ (Module.finBasis ℚ E b))) →
      q.eval₂ χ (fun i => ☆(x i)) = ☆(q.eval₂ (algebraMap E ℂ) x) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    -- Expand the coefficient in the rational basis, before entering the world.
    have key := combination_value Finset.univ (fun b => (Module.finBasis ℚ E).repr a b)
      (fun b => algebraMap E ℂ (Module.finBasis ℚ E b))
    eventually M =>
    intro _ χ x hb
    have hχ : χ a = ∑ b, ((Module.finBasis ℚ E).repr a b : ★ ℂ) *
        χ (Module.finBasis ℚ E b) := by
      conv_lhs => rw [← (Module.finBasis ℚ E).sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_rat_smul, Rat.smul_def]
    rw [MvPolynomial.eval₂_C, hχ]
    simp only [hb]
    rw [‡key]
    transfer
    rw [MvPolynomial.eval₂_C]
    conv_rhs => rw [← (Module.finBasis ℚ E).sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_rat_smul, Rat.smul_def]
  | add p q hp hq =>
    eventually M =>
    intro _ χ x hb
    rw [MvPolynomial.eval₂_add, ‡hp χ x hb, ‡hq χ x hb]
    transfer
    simp
  | mul_X p j hp =>
    eventually M =>
    intro _ χ x hb
    rw [MvPolynomial.eval₂_mul, ‡hp χ x hb, MvPolynomial.eval₂_X]
    transfer
    simp

end SectionConjecture.LogBound.SeedCategory.GenericArcs
