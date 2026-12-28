import SectionConjecture.LogBound.PriceChange.FibrePool

/-!
# A scalar pool for a finite family of seed charges

Trchoice 89–104. Reserve the maximum tax and a common price over the
fixed seeds before repeating any of their scalar paths at the marks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith
open Transport Adapter MarkedCharts MovingGates

/-- One pool on the given common order. The summed budget also covers
the archimedean unit when the index type is empty. -/
theorem joint_scalar_pool {I : Type} [Fintype I] (e : ℕ+) (P : I → Pool) :
    ∃ p : Pool, p.e = e ∧ p.tax = Finset.univ.sup (fun i => (P i).tax) ∧
      (∀ i v, (P i).w.s v ≤ p.w.z v) ∧
      (∀ v, p.w.s v ≤ (∑ i, (P i).w.s v) + 1) ∧
      ∀ (d : ℕ) (H : ℝ) (R : I → ℕ), 1 ≤ H → (∀ i, (P i).Charged d H (R i)) →
        p.Charged d H ((∑ i, R i) + 1) := by
  let s := CompositeHeights.Airy.joint Finset.univ (fun i => (P i).w.s)
  let t := s + CompositeHeights.Airy.arch 1 zero_le_one
  have lamp (v : Emb qbar) : infinity v.base ≤ t v := by
    rw [show infinity v.base = v.arch 1 by simp [infinity, Emb.arch]]
    exact le_add_of_nonneg_left (s.nonneg v)
  let p : Pool :=
    ⟨e, ⟨t, s, fun v => le_add_of_nonneg_right (v.arch_nonneg zero_le_one), lamp⟩,
      Finset.univ.sup (fun i => (P i).tax)⟩
  refine ⟨p, rfl, rfl, ?_, ?_, ?_⟩
  · exact fun i v => CompositeHeights.Airy.le_joint Finset.univ
      (fun j => (P j).w.s) v (Finset.mem_univ i)
  · exact fun v => add_le_add le_rfl (v.arch_le zero_le_one)
  intro d H R hH paid
  refine ⟨?_, hH, ?_⟩
  · change 2 * (2 ^ d * Finset.univ.sup (fun i => (P i).tax)) ≤ _
    by_cases h : (Finset.univ : Finset I).Nonempty
    · obtain ⟨i, hi, top⟩ := Finset.exists_mem_eq_sup Finset.univ h (fun i => (P i).tax)
      rw [top]
      exact (paid i).rate.trans
        ((Finset.single_le_sum (f := R) (fun _ _ => Nat.zero_le _) hi).trans
          (Nat.le_succ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  · change Emb.mean qbar (fun v => (∑ i, (P i).w.s v) + v.arch 1) ≤ _
    rw [Emb.mean_add, Emb.mean_arch, Emb.mean_sum Finset.univ (fun i => (P i).w.s.val),
      Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul, one_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun i _ => (paid i).low) hH

end SectionConjecture.LogBound.SeedEstimates
