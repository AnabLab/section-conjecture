import SectionConjecture.LogBound.Branches.Lift
import SectionConjecture.LogBound.Packets

/-!
# Branches of the actual approximation over the packet disk

Proposition 12.1 (`prop:two`). S supplies the separate equations and
derivative bounds on the original approximation sequence. We use that
same sequence at its dyadic scales. The threshold works for every
algebraic coefficient field and every point of the parameter disk.
-/

open Filter
open OAI.NumberTheory.Transcendence.Arith.Elim
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Approximation.Centres

noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)

theorem derivative_room :
    ∀ᶠ n in atTop, (s.family.k n : ℝ) ^ (1 - s.family.ξ) < (s.scale n : ℝ) / 2 := by
  have ht := (tendsto_rpow_atTop s.family.hξ.1).comp (scale_tendsto s.family)
  filter_upwards [ht.eventually (eventually_gt_atTop 4)] with n hn
  change (4 : ℝ) < (s.family.k n : ℝ) ^ s.family.ξ at hn
  have hk : (0 : ℝ) < s.family.k n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (s.family.k_large n)
  have h := mul_lt_mul_of_pos_left hn (Real.rpow_pos_of_pos hk (1 - s.family.ξ))
  rw [← Real.rpow_add hk, sub_add_cancel, Real.rpow_one] at h
  have hd : (s.family.k n : ℝ) < 2 * s.scale n := by
    exact_mod_cast lt_twice_dyadic (s.family.k n)
  linarith

theorem branch_root (n : ℕ)
    (hn : (s.family.k n : ℝ) ^ (1 - s.family.ξ) < (s.scale n : ℝ) / 2) (i : Option ι) :
    ∃ P : MvPolynomial (Option (Fin s.m)) ℤ, (atTuple s.base P).IsRoot (s.family.w n i) ∧
      Real.exp (-(s.scale n : ℝ) / 2) < ‖(atTuple s.base P).derivative.eval (s.family.w n i)‖ := by
  obtain ⟨P, _, _, _, hp, hd⟩ := (s.family.sheet n).root i
  have h : Real.exp (-(s.scale n : ℝ) / 2) <
      Real.exp (-((s.family.k n : ℝ) ^ (1 - s.family.ξ))) := by
    rw [neg_div]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hn)
  exact ⟨P, hp, h.trans_le hd⟩

private theorem disk_size {m : ℕ} {a z : Fin m → ℂ_[p]} {k : ℝ}
    (hz : z ∈ omega a k) (i : Fin m) :
    ‖z i - a i‖ ≤ Real.exp (-k / 2) * Real.exp (-k / 2) := by
  rw [← dist_eq_norm, ← Real.exp_add, show -k / 2 + -k / 2 = -k by ring]
  exact (dist_le_pi_dist _ _ i).trans (Metric.mem_ball.mp hz).le

/-- The branch before undoing the fixed homothety. -/
theorem normalized :
    ∀ᶠ n in atTop, ∀ (E : Type) [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]
      [Algebra E ℂ_[p]], ∀ z ∈ omega s.base (s.scale n),
      ∃ u : Algebra.adjoin E (Set.range s.base ∪ Set.range (s.family.w n)) →ₐ[E] ℂ_[p],
        (∀ i h, u ⟨s.base i, h⟩ = z i) ∧
          ∀ j h, ‖u ⟨s.family.w n j, h⟩ - s.family.w n j‖ ≤ Real.exp (-(s.scale n : ℝ) / 2) := by
  filter_upwards [s.derivative_room] with n hn
  intro E _ _ _ _ z hz
  have roots : Branches.Equations s.base (s.family.w n) (Real.exp (-(s.scale n : ℝ) / 2)) := by
    -- The approximation uses the completion algebra, while the general
    -- lift on a normed field uses the canonical integer algebra.
    unfold Branches.Equations
    have h : (inferInstance : Algebra ℤ ℂ_[p]) = Ring.toIntAlgebra ℂ_[p] :=
      Subsingleton.elim _ _
    rw [← h]
    exact s.branch_root n hn
  exact Branches.lift (w := s.family.w n) (r := Real.exp (-(s.scale n : ℝ) / 2))
    (s.independent E) (fun i => s.unit (s.idx i))
    (norm_le_one s.family s.unit n) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))
    (disk_size hz) roots

end
end SectionConjecture.LogBound.Approximation.Centres
