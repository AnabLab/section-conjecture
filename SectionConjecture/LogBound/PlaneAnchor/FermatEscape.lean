import Mathlib.Analysis.Complex.Polynomial.Basic
import SectionConjecture.LogBound.PlaneAnchor.Fermat
import SectionConjecture.LogBound.PlaneAnchor.FermatNode

/-!
# A second endpoint on the singular member of the Fermat deformation

Prefix III of the log bound. The broken segment from 1 to 0 and then
to b maps into the open right half-plane except at the two ends.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Polynomial in
/-- The summand with `a = 1` has a root with negative real part, since its roots sum to zero
and one of them is `1`. -/
private lemma exists_root_re_neg {d : ℕ} (hd : 3 ≤ d) :
    ∃ b : ℂ, b.re < 0 ∧ P d 1 b = 0 := by
  have hev : ∀ x : ℂ, (summand d 1).eval x = P d 1 x := fun x => by simp [P]
  have hdeg : (summand d 1).natDegree = d := by
    unfold summand
    compute_degree!
    all_goals simp [show d ≠ 1 by omega, show d ≠ 0 by omega, show 1 ≤ d by omega]
  have hmon : (summand d 1).Monic := by
    rw [Monic, leadingCoeff, hdeg]
    simp [summand, coeff_X_pow, coeff_X, coeff_one, show 1 ≠ d by omega, show d ≠ 0 by omega]
  have hnext : (summand d 1).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hdeg]
    have h1 : d - 1 ≠ 1 := by omega
    have h0 : d - 1 ≠ 0 := by omega
    have h2 : d - 1 ≠ d := by omega
    simp [summand, coeff_X_pow, coeff_X, coeff_one, h0, h2, Ne.symm h1]
  have hsum : (summand d 1).roots.sum = 0 := by
    have := (IsAlgClosed.splits (summand d 1)).nextCoeff_eq_neg_sum_roots_of_monic hmon
    rw [hnext] at this
    exact neg_eq_zero.1 this.symm
  have hmem : (1 : ℂ) ∈ (summand d 1).roots := by
    rw [mem_roots hmon.ne_zero, IsRoot, hev]
    simp [P]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  rw [hs, Multiset.sum_cons] at hsum
  have hre : (s.map Complex.re).sum = -1 := by
    have hmap : ∀ u : Multiset ℂ, u.sum.re = (u.map Complex.re).sum := fun u =>
      Multiset.induction_on u (by simp) fun a u ih => by simp [ih]
    have := congrArg Complex.re hsum
    rw [Complex.add_re, Complex.one_re, Complex.zero_re, hmap] at this
    linarith
  by_contra! hall
  have : 0 ≤ (s.map Complex.re).sum := by
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    by_contra hneg
    have hb' : b ∈ (summand d 1).roots := by rw [hs]; exact Multiset.mem_cons_of_mem hb
    rw [mem_roots hmon.ne_zero, IsRoot, hev] at hb'
    exact hall b (lt_of_not_ge hneg) hb'
  linarith

/-- A path of values on which the two opposite inverse branches can
be continued to a common smooth point on the singular fibre. -/
theorem escape_endpoint {d : ℕ} (hd : 3 ≤ d) :
    ∃ b : ℂ, b.re < 0 ∧ P d 1 b = 0 ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        0 < (P d 1 (t : ℂ)).re ∧ 0 < (P d 1 ((t : ℂ) * b)).re := by
  obtain ⟨b, hb, hPb⟩ := exists_root_re_neg hd
  refine ⟨b, hb, hPb, fun t ht0 ht1 => ⟨?_, ?_⟩⟩
  · have hreal : P d 1 (t : ℂ) = (((P d 1 (t : ℂ)).re : ℝ) : ℂ) := by
      have e : P d 1 (t : ℂ) = ((t ^ d - d * t + (d - 1) : ℝ) : ℂ) := by
        simp [P]
      rw [e, Complex.ofReal_re]
    by_contra! hle
    have := real_root hd (h := 1) (s := -(P d 1 (t : ℂ)).re) zero_le_one (by linarith) ht0
      (by rw [Complex.ofReal_neg, neg_neg]; exact hreal)
    linarith [this.1]
  · have hd1 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have htd : t ^ d ≤ t := pow_le_of_le_one ht0 ht1.le (by omega)
    have htd0 : 0 ≤ t ^ d := pow_nonneg ht0 d
    have hb' : b ^ d = d * b - (d - 1) := by
      simp only [P, Complex.ofReal_one, one_pow, mul_one] at hPb
      linear_combination hPb
    have e : P d 1 ((t : ℂ) * b) =
        (((d - 1) * (1 - t ^ d) : ℝ) : ℂ) - ((d * (t - t ^ d) : ℝ) : ℂ) * b := by
      simp only [P, Complex.ofReal_one, one_pow, mul_one, mul_pow, hb']
      push_cast
      ring
    rw [e, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have h1 : 0 < (d - 1) * (1 - t ^ d) := by
      have : t ^ d < 1 := lt_of_le_of_lt htd ht1
      exact mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ d * (t - t ^ d) := by nlinarith
    nlinarith [mul_nonneg h2 (neg_nonneg.2 hb.le)]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
