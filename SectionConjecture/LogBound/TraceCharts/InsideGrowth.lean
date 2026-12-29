import SectionConjecture.LogBound.TraceCharts.Principal
import SectionConjecture.LogBound.TraceCharts.LiftInside

/-!
# Growth of regular functions along bounded sections

Bound the values of the parameter and a finite set of algebra
generators. These bounds control every fixed function on the
étale chart with the same linear dependence on trace depth.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Polynomial
open Real (exp)

theorem two_le_exp_depth {L : ℝ} (hL : 0 ≤ L) : 2 ≤ exp (1 + L) := by
  linarith [Real.add_one_le_exp (1 + L)]

variable {R T : Type} [CommRing R] [CommRing T]

/-- Choose one exponent for a finite list of regular functions. -/
theorem Growth.finite {P : ℝ → (R →+* ℂ) → Prop} (hP : Growth P)
    {ι : Type} [Finite ι] (a : ι → R) :
    ∃ B > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ x, P L x →
      ∀ i, ‖x (a i)‖ ≤ exp (B * (1 + L)) := by
  choose b _ hb using fun i => hP (a i)
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 M, by positivity, fun L hL x hx i => (hb i L hL x hx).trans ?_⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((hM (Set.mem_range_self i)).trans (le_max_right ..)) (by positivity))

namespace EtaleLift

variable [Algebra R[X] T] {P : ℝ → (R →+* ℂ) → Prop}

private theorem add_bound {a b c A B L : ℝ} (hL : 0 ≤ L)
    (h : c ≤ a + b) (ha : a ≤ exp (A * (1 + L))) (hb : b ≤ exp (B * (1 + L))) :
    c ≤ exp ((max A B + 1) * (1 + L)) := by
  have h₁ : a ≤ exp (max A B * (1 + L)) := ha.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have h₂ : b ≤ exp (max A B * (1 + L)) := hb.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  rw [add_mul, one_mul, Real.exp_add]
  exact le_trans (by linarith : c ≤ exp (max A B * (1 + L)) * 2)
    (mul_le_mul_of_nonneg_left (two_le_exp_depth hL) (Real.exp_pos _).le)

/-- Growth on the entire closed set of solutions in the chosen bounds. -/
theorem growth_inside (ev : T →+* R) (hP : Growth P) {U : Finset T}
    (hU : Algebra.adjoin R[X] (↑U : Set T) = ⊤) :
    Growth (fun L y => ∃ x, P L x ∧ Inside ev U x y) := by
  intro t
  have ht : t ∈ Algebra.adjoin R[X] (↑U : Set T) := hU ▸ Algebra.mem_top
  induction ht using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨B, hB, hb⟩ := hP (ev a)
    refine ⟨max 0 B + 1, by positivity, ?_⟩
    rintro L hL y ⟨x, hx, hy⟩
    apply add_bound hL (norm_le_norm_sub_add (y a) (x (ev a))) _ (hb L hL x hx)
    rw [zero_mul, Real.exp_zero]
    exact (hy.2.2 a ha).trans (by norm_num)
  | algebraMap p =>
    induction p using Polynomial.induction_on' with
    | monomial i a =>
      obtain ⟨B, hB, hb⟩ := hP a
      refine ⟨B, hB, ?_⟩
      rintro L hL y ⟨x, hx, hy⟩
      rw [hy.2.1, eval₂_monomial, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy.1)).trans
        (hb L hL x hx)
    | add p q hp hq =>
      obtain ⟨A, hA, ha⟩ := hp
      obtain ⟨B, hB, hb⟩ := hq
      refine ⟨max A B + 1, by positivity, fun L hL y hy => ?_⟩
      rw [map_add, map_add]
      exact add_bound hL (norm_add_le _ _) (ha L hL y hy) (hb L hL y hy)
  | add a b _ _ ia ib =>
    obtain ⟨A, hA, ha⟩ := ia
    obtain ⟨B, hB, hb⟩ := ib
    refine ⟨max A B + 1, by positivity, fun L hL y hy => ?_⟩
    rw [map_add]
    exact add_bound hL (norm_add_le _ _) (ha L hL y hy) (hb L hL y hy)
  | mul a b _ _ ia ib =>
    obtain ⟨A, hA, ha⟩ := ia
    obtain ⟨B, hB, hb⟩ := ib
    refine ⟨A + B, by positivity, fun L hL y hy => ?_⟩
    rw [map_mul, norm_mul, add_mul, Real.exp_add]
    exact mul_le_mul (ha L hL y hy) (hb L hL y hy) (norm_nonneg _) (Real.exp_pos _).le

end EtaleLift

end SectionConjecture.LogBound.TraceCharts
