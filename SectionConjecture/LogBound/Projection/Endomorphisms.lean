import SectionConjecture.LogBound.Kummer.Average
import SectionConjecture.LogBound.Kummer.GaloisAlgebra
import Mathlib.RingTheory.Artinian.Module

/-!
# Descending semisimplicity to the rational endomorphism algebra

A trace argument for the geometric step of Proposition 11.1.
The rational algebra acts faithfully and its span over a larger field
is the commutant of a semisimple action. Multiples of a radical element
have trace zero. The trace-preserving average makes this true against
arbitrary matrices. Thus the radical is zero.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

namespace Regular

open LinearMap

variable {K V R : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Ring R] [IsArtinianRing R]

omit [CharZero K] in
theorem detect {Y : Module.End K V} (h : ∀ X, trace K V (X * Y) = 0) : Y = 0 := by
  ext v
  refine (Module.forall_dual_apply_eq_zero_iff K (Y v)).mp fun f => ?_
  have he : f.smulRight v * Y = (f.comp Y).smulRight v := rfl
  have ht := h (f.smulRight v)
  rw [he, trace_smulRight] at ht
  exact ht

omit [CharZero K] [Module.Finite K V] in
theorem radicalTrace (g : R →+* Module.End K V) {y : R} (hy : y ∈ Ring.jacobson R)
    (X : Module.End K V) (hx : X ∈ Submodule.span K (Set.range g)) :
    trace K V (X * g y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    have hnil : IsNilpotent (x * y) := by
      obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
      have hm := Ideal.pow_mem_pow ((Ring.jacobson R).mul_mem_left x hy) n
      rw [hn] at hm
      exact ⟨n, hm⟩
    rw [← map_mul]
    exact (isNilpotent_trace_of_isNilpotent (hnil.map g)).eq_zero
  | zero => rw [zero_mul, map_zero]
  | add _ _ _ _ hu hv => rw [add_mul, map_add, hu, hv, zero_add]
  | smul _ _ _ hu => rw [smul_mul_assoc, map_smul, hu, smul_zero]

theorem semisimple_commutant (A : Subalgebra K (Module.End K V)) [IsSemisimpleRing A]
    (g : R →+* Module.End K V) (ginj : Function.Injective g)
    (hc : ∀ (a : A) (y : R), A.val a * g y = g y * A.val a)
    (hs : ∀ X : Module.End K V, (∀ a : A, a.val * X = X * a.val) →
      X ∈ Submodule.span K (Set.range g)) : IsSemisimpleRing R := by
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  refine bot_unique fun y hy => ?_
  change y = 0
  apply ginj
  rw [map_zero]
  apply detect
  intro X
  let b := Module.finBasis K A
  have he : average b A.val (X * g y) = average b A.val X * g y := by
    unfold average
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_assoc _ (g y), ← hc (partner K b i) y, ← mul_assoc]
  rw [← trace_average b A.val (X * g y), he]
  exact radicalTrace g hy _ (hs _ (commute b A.val X))

end Regular

end
end SectionConjecture.LogBound.Kummer
