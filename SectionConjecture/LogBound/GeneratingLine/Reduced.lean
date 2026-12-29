import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
Reduction of the complement on a boundary chart for the generating line in #2721 and #3672.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MvPolynomial

/-- Remove repeated factors before adjoining the two vertical coordinates.
Nonvanishing at the specified face point excludes either coordinate as a factor. -/
theorem exists_reduced {E ι : Type} [Field E] [Algebra E ℂ] [Fintype ι]
    (l r : ι) (hlr : l ≠ r) (p : MvPolynomial ι E) (x : ι → ℂ)
    (xl : x l = 0) (xr : x r = 0) (h : MvPolynomial.aeval x p ≠ 0) :
    ∃ (q : MvPolynomial ι E) (n : ℕ), Squarefree q ∧ q ∣ p ∧ p ∣ q ^ n ∧
      Squarefree (MvPolynomial.X l * MvPolynomial.X r * q) := by
  have hp : p ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
  obtain ⟨q, n, hq, hqp, hpq⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  have hpX (i : ι) : Prime (X i : MvPolynomial ι E) := X_prime
  have hn (i : ι) (hi : x i = 0) : IsRelPrime (X i) q := by
    apply (hpX i).irreducible.isRelPrime_iff_not_dvd.mpr
    intro hd
    obtain ⟨t, ht⟩ := hd.trans hqp
    exact h (by rw [ht, map_mul, aeval_X, hi, zero_mul])
  have hr : IsRelPrime (X l : MvPolynomial ι E) (X r) :=
    (hpX l).irreducible.isRelPrime_iff_not_dvd.mpr (fun hd => hlr (X_dvd_X.mp hd))
  exact ⟨q, n, hq, hqp, hpq, squarefree_mul_iff.mpr ⟨(hn l xl).mul_left (hn r xr),
    squarefree_mul_iff.mpr ⟨hr, (hpX l).squarefree, (hpX r).squarefree⟩, hq⟩⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
