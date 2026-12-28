import SectionConjecture.LogBound.MarkedCharts.CuspRay

/-!
# Restricting to degree zero in a kept variable

Trmark 190–207 and 397–425. Apply to the root exponent of the
regular normalization and its restriction to the horizontal fibre.
The other coordinates are the same on both sides.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates.Subst

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith

variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
    (s : Subst A J qbar) {k : A} (hk : k ∉ s.moved)
    {f g : Puiseux A qbar} (face : ∀ i, g.coeff i = if i k = 0 then f.coeff i else 0)

include hk face in
/-- Taking the degree-zero terms of one retained variable commutes with
substitution and preserves absolute convergence at the same argument. -/
theorem absolute_kept_face {v : Option Nat.Primes} (σ : qbar →+* completedAt v)
    (z : J → completedAt v) (h : Absolute σ z (s.run f)) :
    (∀ i, (s.run g).coeff i = if i (s.ι k) = 0 then (s.run f).coeff i else 0) ∧
      Absolute σ z (s.run g) := by
  classical
  have hterm (i : A → ℤ) (a : J → ℤ) :
      (s.term g i).coeff a = if a (s.ι k) = 0 then (s.term f i).coeff a else 0 := by
    have hg : s.term g i = if i k = 0 then s.term f i else 0 := by
      unfold Subst.term
      rw [face]
      split_ifs <;> simp
    by_cases hf : (s.term f i).coeff a = 0
    · rw [hg]
      split_ifs <;> simp [hf]
    · rw [hg, (s.mem_box hf).1 k hk]
      split_ifs <;> simp
  have hcoeff (a : J → ℤ) :
      (s.run g).coeff a = if a (s.ι k) = 0 then (s.run f).coeff a else 0 := by
    obtain ⟨t, hf, hg⟩ := ((s.soon f a).and (s.soon g a)).exists
    rw [← hf, ← hg, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
    simp_rw [hterm]
    split_ifs <;> simp
  refine ⟨hcoeff, fun i hi j hj => h.regular i ?_ j hj, ?_⟩
  · rw [HahnSeries.mem_support, hcoeff] at hi
    split_ifs at hi
    · exact hi
    · exact absurd rfl hi
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) h.summable
    simp only [Puiseux.term, hcoeff]
    split_ifs
    · exact le_rfl
    · rw [map_zero, zero_mul, norm_zero]
      exact norm_nonneg _

end SectionConjecture.LogBound.MovingGates.Subst
