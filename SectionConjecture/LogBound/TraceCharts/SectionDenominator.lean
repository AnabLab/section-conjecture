import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Linear control at the section of an étale parameter

Trmark 453–464. Apply the separability idempotent to the two
reductions modulo σ, one through the prescribed section. Lifting
the result gives a common denominator for the increments of all
regular functions. Its value along the section is one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.EtaleLift

open Polynomial Algebra.FormallyUnramified
open scoped TensorProduct

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R[X] T] [Algebra.Etale R[X] T]

/-- A common denominator separating the prescribed section at zero
from all other branches. -/
theorem section_denominator (ev : T →+* R) (h : ev.comp (algebraMap R[X] T) = evalRingHom 0) :
    ∃ d : T, ev d = 1 ∧ ∀ a : T, ∃ b : T,
      (a - algebraMap R[X] T (C (ev a))) * d = algebraMap R[X] T X * b := by
  let u := algebraMap R[X] T
  have he (v : R[X]) : ev (u v) = eval 0 v := RingHom.congr_fun h v
  let I := Ideal.span ({u X} : Set T)
  let π := Ideal.Quotient.mk I
  have hz : π (u X) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  let f : T →ₐ[R[X]] T ⧸ I := Ideal.Quotient.mkₐ _ _
  let τ := (u.comp C).comp ev
  have eq : (π.comp τ).comp u = π.comp u := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [τ, RingHom.comp_apply, he, eval_C]
    · simp only [τ, RingHom.comp_apply, he, eval_X, map_zero, hz]
  let g : T →ₐ[R[X]] T ⧸ I := ⟨π.comp τ, fun v =>
    (RingHom.congr_fun eq v).trans (Ideal.Quotient.mk_algebraMap _ _ _)⟩
  let l := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (l (elem R[X] T))
  refine ⟨d, ?_, fun a => ?_⟩
  · have hI : I ≤ RingHom.ker ev := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, he, eval_X]
    let e := Ideal.Quotient.lift I ev (fun a ha => hI ha)
    have red (t : T ⊗[R[X]] T) : e (l t) = ev (Algebra.TensorProduct.lmul' R[X] t) := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | tmul a b =>
        rw [Algebra.TensorProduct.lmul'_apply_tmul]
        change e (π a * π (u (C (ev b)))) = ev (a * b)
        rw [map_mul, map_mul]
        change ev a * ev (u (C (ev b))) = _
        rw [he, eval_C]
    change e (Ideal.Quotient.mk I d) = 1
    rw [hd, red, lmul_elem, map_one]
  · change u X ∣ (a - u (C (ev a))) * d
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, hd]
    have ht := congrArg l (one_tmul_mul_elem (R := R[X]) (S := T) a)
    simp only [l, map_mul, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at ht
    rw [sub_mul, sub_eq_zero]
    exact ht.symm

end SectionConjecture.LogBound.TraceCharts.EtaleLift
