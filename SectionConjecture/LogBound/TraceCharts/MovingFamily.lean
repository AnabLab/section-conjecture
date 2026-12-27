import SectionConjecture.LogBound.TraceCharts.MovingRadius

/-!
# Families of moving chart points with controlled growth

The depth and base point may vary. For a fixed finite list of
functions, retain a first-order bound relative to the zero section
as well as growth of every regular function at the displaced points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Polynomial
open Real (exp)

variable {E R T : Type} [CommRing E] [CommRing R] [CommRing T]
  {P : ℝ → (E →+* ℂ) → Prop}

theorem Growth.restrict (hP : Growth P) (i : R →+* E) :
    Growth (fun L y => ∃ x, P L x ∧ y = x.comp i) := by
  intro a
  obtain ⟨B, hB, h⟩ := hP (i a)
  refine ⟨B, hB, ?_⟩
  rintro L hL _ ⟨x, hx, rfl⟩
  exact h L hL x hx

theorem Growth.separated (hP : Growth P) {ι : Type} [Finite ι]
    (a : ι → E) (ha : ∀ i, IsUnit (a i)) :
    ∃ B > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ x, P L x →
      ∀ i, exp (-B * (1 + L)) ≤ ‖x (a i)‖ := by
  obtain ⟨B, hB, h⟩ := hP.finite (fun i => (↑(ha i).unit⁻¹ : E))
  refine ⟨B, hB, fun L hL x hx i => ?_⟩
  have hi : ‖x (a i)‖ * ‖x (↑(ha i).unit⁻¹ : E)‖ = 1 := by
    rw [← norm_mul, ← map_mul, (ha i).mul_val_inv, map_one, norm_one]
  rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  refine hi.ge.trans ?_
  exact mul_le_mul_of_nonneg_left (h L hL x hx i) (norm_nonneg _)

/-- A unit of slack in the exponent gives a factor of at least two. -/
theorem depth_slack {A B L : ℝ} (hL : 0 ≤ L) (h : A + 1 ≤ B) :
    2 * exp (A * (1 + L)) ≤ exp (B * (1 + L)) := by
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1 + L))
  rw [add_mul, one_mul, add_comm, Real.exp_add] at hh
  exact (mul_le_mul_of_nonneg_right (two_le_exp_depth hL) (Real.exp_pos _).le).trans hh

namespace EtaleLift

variable [Algebra R[X] T] [Algebra.Etale R[X] T]

theorem moving_family (ev : T →+* R) (he : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    (incl : R →+* E) (hP : Growth P) (U : Finset T) :
    ∃ B > (0 : ℝ), ∃ Q : ℝ → (T →+* ℂ) → Prop, Growth Q ∧
      ∀ L ≥ (0 : ℝ), ∀ x, P L x →
        ∃ b : ℂ → T →+* ℂ, b 0 = (x.comp incl).comp ev ∧
          ∀ s : ℂ, ‖s‖ < exp (-B * (1 + L)) →
            (∀ a, b s (algebraMap R[X] T a) = eval₂ (x.comp incl) s a) ∧
            (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧ Q L (b s) ∧
            ∀ t ∈ U, ‖b s t - x (incl (ev t))‖ ≤ ‖s‖ * exp (B * (1 + L)) := by
  classical
  obtain ⟨v, hv⟩ := Algebra.FiniteType.out (R := R[X]) (A := T)
  obtain ⟨A, hA, h⟩ := moving_radius ev he (hP.restrict incl) (v ∪ U)
  refine ⟨A + 1, by positivity, _, growth_inside ev (hP.restrict incl) hv, fun L hL x hx => ?_⟩
  obtain ⟨b, hb, h'⟩ := h L hL (x.comp incl) ⟨x, hx, rfl⟩
  refine ⟨b, hb, fun s hs => ?_⟩
  have small : ‖s‖ < exp (-A * (1+L)) :=
    hs.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  obtain ⟨ha, ht, hd⟩ := h' s small
  refine ⟨ha, ht, ⟨_, ⟨x, hx, rfl⟩, ?_⟩, fun t hu => ?_⟩
  · have hz := ha X
    rw [eval₂_X] at hz
    unfold Inside
    rw [hz]
    refine ⟨small.le.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))), ha, fun t hu => ?_⟩
    refine (hd t (Finset.mem_union_left _ hu)).trans ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_right_comm]
    have hh := depth_slack hL (show -(A+1) + 1 ≤ -A by linarith)
    apply le_trans (mul_le_mul_of_nonneg_right
      ((mul_comm ‖s‖ 2).le.trans ((mul_le_mul_of_nonneg_left hs.le (by norm_num)).trans hh))
      (Real.exp_pos _).le)
    rw [neg_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
  · exact (hd t (Finset.mem_union_right _ hu)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _))

end EtaleLift

end SectionConjecture.LogBound.TraceCharts
