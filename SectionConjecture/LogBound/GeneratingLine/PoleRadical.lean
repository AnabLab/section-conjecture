import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
Fixed poles and the moving divisor on the generating line for #2721 and #3672.
-/

set_option autoImplicit false

noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

/-- Replace a fixed denominator by a separable monic polynomial over the
same field, with the same vanishing locus after any extension. -/
theorem exists_pole_radical {E : Type} [Field E] [Algebra E ℂ] (p : E[X])
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    ∃ d : E[X], d.Monic ∧ d.Separable ∧ d.eval 0 ≠ 0 ∧ d.eval 1 ≠ 0 ∧ d ∣ p ∧
      ∃ n : ℕ, p ∣ d ^ n := by
  classical
  let _ : CharZero E := (algebraMap E ℂ).charZero
  have hp : p ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  obtain ⟨q, n, hq, hqp, hpq⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  have hd : normalize q ∣ p := normalize_dvd_iff.mpr hqp
  have he (t : E) (ht : p.eval t ≠ 0) : (normalize q).eval t ≠ 0 := by
    obtain ⟨u, hu⟩ := hd
    intro hz
    exact ht (by rw [hu, eval_mul, hz, zero_mul])
  refine ⟨normalize q, monic_normalize hq.ne_zero, ?_, he 0 h0, he 1 h1, hd, n, ?_⟩
  · exact PerfectField.separable_iff_squarefree.mpr
      ((normalize_associated q).squarefree_iff.mpr hq)
  · exact hpq.trans (pow_dvd_pow_of_dvd (dvd_normalize_iff.mpr dvd_rfl) _)

/-- The cusp and both sets of punctures form a reduced divisor away from
the auxiliary point. Their degrees add without loss. -/
theorem independent_divisor {d D Q : ℂ[X]} (hd : d.Separable) (hd0 : d.eval 0 ≠ 0)
    (hd1 : d.eval 1 ≠ 0) (hD : d ∣ D) (hQ : Q.Separable) (hq0 : Q.eval 0 ≠ 0)
    (hq1 : Q.eval 1 ≠ 0) (hc : IsCoprime Q D) (hn : 0 < Q.natDegree) :
    (X * d * Q).Separable ∧ (X * d * Q).eval 1 ≠ 0 ∧
      (X * d * Q).natDegree = 1 + d.natDegree + Q.natDegree := by
  have hx (p : ℂ[X]) (hp : p.eval 0 ≠ 0) : IsCoprime X p := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  have ha := separable_X.mul hd (hx d hd0)
  have hb : IsCoprime d Q := hc.symm.of_isCoprime_of_dvd_left hD
  refine ⟨ha.mul hQ ((hx Q hq0).mul_left hb), ?_, ?_⟩
  · simpa only [eval_mul, eval_X, one_mul] using mul_ne_zero hd1 hq1
  · rw [natDegree_mul ha.ne_zero (ne_zero_of_natDegree_gt hn),
      natDegree_mul X_ne_zero hd.ne_zero, natDegree_X]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
