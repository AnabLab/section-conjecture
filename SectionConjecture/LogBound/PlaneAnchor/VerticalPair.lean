import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Div

/-! # The quadratic coefficient at a double value

This proves the double-value coefficient test in C2.2 of the plane anchor construction
(issue #3655, part of the plan on issue #2721).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

/-- Translate a product of linear factors at a value attained exactly twice. -/
theorem vertical_pair {K I : Type} [Field K] [Fintype I] (v : I → K)
    (q : K[X]) (a : K) (f : Bool → I)
    (hf : Function.Injective f) (hv : ∀ i, v i = a ↔ i ∈ Set.range f)
    (hq : q = ∏ i, (X - C (v i))) :
    let r := q.comp (X + C a)
    r.coeff 0 = 0 ∧ r.coeff 1 = 0 ∧ r.coeff 2 ≠ 0 := by
  classical
  intro r
  let s : Finset I := (Finset.univ.erase (f false)).erase (f true)
  let g : K[X] := ∏ i ∈ s, (X - C (v i - a))
  have hfalse : v (f false) = a := (hv _).mpr ⟨false, rfl⟩
  have htrue : v (f true) = a := (hv _).mpr ⟨true, rfl⟩
  have hne : f true ≠ f false := hf.ne (by decide)
  have ht : f true ∈ (Finset.univ : Finset I).erase (f false) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hr : r = X ^ 2 * g := by
    change q.comp (X + C a) = _
    rw [hq, prod_comp]
    have htrans (i : I) :
        (X - C (v i)).comp (X + C a) = X - C (v i - a) := by
      simp only [sub_comp, X_comp, C_comp, map_sub, sub_sub_eq_add_sub]
    simp_rw [htrans]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (X - C (v i - a) : K[X])) (Finset.mem_univ (f false)),
      ← Finset.mul_prod_erase (Finset.univ.erase (f false)) _ ht]
    simp only [hfalse, htrue, sub_self, map_zero, sub_zero]
    change X * (X * g) = X ^ 2 * g
    rw [pow_two, mul_assoc]
  have hg : g.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    change (∏ i ∈ s, (X - C (v i - a) : K[X])).eval 0 ≠ 0
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    have hi' : i ≠ f true ∧ i ≠ f false := by
      simpa only [s, Finset.mem_erase, Finset.mem_univ, and_true] using hi
    have hvi : v i ≠ a := by
      intro h
      obtain ⟨b, hb⟩ := (hv i).mp h
      cases b with
      | false => exact hi'.2 hb.symm
      | true => exact hi'.1 hb.symm
    simpa only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero] using sub_ne_zero.mpr hvi
  rw [hr]
  simpa [coeff_X_pow_mul'] using hg

end SectionConjecture.LogBound.PlaneAnchor
