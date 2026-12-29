import SectionConjecture.LogBound.TraceCharts.InsideGrowth
import SectionConjecture.LogBound.TraceCharts.SectionDenominator

/-!
# A uniform disc for the moving chart at trace depth L

The common denominator equals one on the section and stays away
from zero on the closed set of bounded solutions. The section
identities and growth of regular functions force strict inequalities
on a small parameter disc. Continue the lift inside this set.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.EtaleLift

open Polynomial
open Real (exp)

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R[X] T]
  {P : ℝ → (R →+* ℂ) → Prop}

private theorem inside_displacement (ev : T →+* R)
    {U : Finset T} (hU : Algebra.adjoin R[X] (↑U : Set T) = ⊤)
    {d : T} (hd : ev d = 1) (hdu : d ∈ U)
    (he : ∀ a : T, ∃ b : T,
      (a - algebraMap R[X] T (C (ev a))) * d = algebraMap R[X] T X * b) (hP : Growth P) :
    ∃ B > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ x, P L x → ∀ y, Inside ev U x y →
      ∀ t ∈ U, ‖y t - x (ev t)‖ ≤ ‖y (algebraMap R[X] T X)‖ * exp (B * (1 + L)) := by
  choose b hb using he
  obtain ⟨B, hB, h⟩ := (growth_inside ev hP hU).finite (fun a : U => b a.val)
  refine ⟨B+1, by positivity, fun L hL x hx y hy t ht => ?_⟩
  have hd' : 1 / 2 ≤ ‖y d‖ := by
    have h₁ := hy.2.2 d hdu
    rw [hd, map_one, norm_sub_rev] at h₁
    have h₂ := norm_le_norm_sub_add (1 : ℂ) (y d)
    rw [norm_one] at h₂
    linarith
  have eq := congrArg (fun a => ‖y a‖) (hb t)
  simp only [map_mul, map_sub, hy.2.1 (C _), eval₂_C, norm_mul] at eq
  have ht' : ‖y (b t)‖ ≤ exp (B * (1 + L)) := h L hL y ⟨x, hx, hy⟩ ⟨t, ht⟩
  rw [add_mul, one_mul, Real.exp_add, ← mul_assoc]
  calc
    _ ≤ ‖y t - x (ev t)‖ * ‖y d‖ * 2 := by nlinarith [norm_nonneg (y t - x (ev t))]
    _ = _ := by rw [eq]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht' (norm_nonneg _))
      (two_le_exp_depth hL) (by norm_num) (by positivity)

private theorem strict {L s : ℝ} (hL : 0 ≤ L) (B : ℝ) (hs : s < exp (-(B+1) * (1+L))) :
    s * exp (B * (1+L)) < 1 / 2 := by
  refine (mul_lt_mul_of_pos_right hs (Real.exp_pos _)).trans_le ?_
  rw [← Real.exp_add, show -(B + 1) * (1 + L) + B * (1 + L) = -(1 + L) by ring,
    Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (two_le_exp_depth hL)

/-- A single exponent controls both the radius and the first-order
displacement of every function on the prescribed finite list. -/
theorem moving_radius [Algebra.Etale R[X] T] (ev : T →+* R)
    (he : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    (hP : Growth P) (U : Finset T) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ x, P L x →
      ∃ b : ℂ → T →+* ℂ, b 0 = x.comp ev ∧
        ∀ s : ℂ, ‖s‖ < exp (-C * (1 + L)) →
          (∀ a, b s (algebraMap R[X] T a) = eval₂ x s a) ∧
          (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧
          (∀ t ∈ U, ‖b s t - x (ev t)‖ ≤ ‖s‖ * exp (C * (1 + L))) := by
  classical
  obtain ⟨d, hd, heq⟩ := section_denominator ev he
  obtain ⟨v, hv⟩ := Algebra.FiniteType.out (R := R[X]) (A := T)
  let V := insert d (v ∪ U)
  have gen : Algebra.adjoin R[X] (↑V : Set T) = ⊤ := by
    apply top_unique
    rw [← hv]
    exact Algebra.adjoin_mono fun a ha => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ha)
  obtain ⟨B, hB, h⟩ := inside_displacement ev gen hd (Finset.mem_insert_self ..) heq hP
  refine ⟨B + 1, by positivity, fun L hL x hx => ?_⟩
  have bd (a : T) : ∃ B : ℝ, ∀ y, Inside ev V x y → ‖y a‖ ≤ B := by
    obtain ⟨A, _, ha⟩ := growth_inside ev hP gen a
    exact ⟨_, fun y hy => ha L hL y ⟨x, hx, hy⟩⟩
  have hu : exp (-(B + 1) * (1 + L)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  obtain ⟨b, hb, h'⟩ := lift_inside ev he V x (Real.exp_pos _) hu bd
    (fun y hy hs a ha => (h L hL x hx y hy a ha).trans_lt (strict hL B hs))
  refine ⟨b, hb, fun s hs => ?_⟩
  obtain ⟨hy, hy', ht⟩ := h' s hs
  refine ⟨hy', ht, fun t ht => ?_⟩
  have hh := h L hL x hx _ hy t (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
  rw [hy', eval₂_X] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _))

end SectionConjecture.LogBound.TraceCharts.EtaleLift
