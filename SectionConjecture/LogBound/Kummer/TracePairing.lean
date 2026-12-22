import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A trace-dual basis for Proposition 11.1 (`prop:kummer2`)

Use the trace of the right regular representation of the semisimple
Galois algebra. Nondegeneracy follows by finding a nonzero idempotent
in any nonzero principal left ideal. The right regular trace also
normalizes the sum of products in the order needed for trace preservation.
-/

open Module LinearMap

namespace SectionConjecture.LogBound.Kummer.Regular

noncomputable section

variable (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]

/-- Trace of multiplication on the right. -/
def tr : A →ₗ[K] K :=
  (trace K A).comp (LinearMap.mul K A).flip

theorem tr_apply (a : A) : tr K a = trace K A (mulRight K a) := rfl

lemma mulRight_prod (a b : A) :
    mulRight K (a * b) = mulRight K b * mulRight K a := by
  ext x
  exact (mul_assoc x a b).symm

theorem tr_mul (a b : A) : tr K (a * b) = tr K (b * a) := by
  rw [tr_apply, tr_apply, mulRight_prod, mulRight_prod, trace_mul_comm]

variable [CharZero K] [Module.Finite K A] [IsSemisimpleRing A]

theorem zero_of_tr {x : A} (h : ∀ a : A, tr K (a * x) = 0) : x = 0 := by
  obtain ⟨e, he, hs⟩ := IsSemisimpleRing.ideal_eq_span_idempotent
    (Ideal.span ({x} : Set A))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (show e ∈ Ideal.span ({x} : Set A) by rw [hs]; exact Ideal.subset_span (by simp))
  have hi : IsIdempotentElem (mulRight K e) := by
    change mulRight K e * mulRight K e = mulRight K e
    rw [← mulRight_prod, he.eq]
  have ht := h a
  rw [ha, tr_apply] at ht
  have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi ht
  have he0 : e = 0 := by simpa using LinearMap.congr_fun hz 1
  have hx := Ideal.subset_span (Set.mem_singleton x)
  rw [hs, he0, Ideal.span_singleton_eq_bot.mpr rfl] at hx
  exact hx

variable (A)

/-- Duality for the regular trace. -/
def dual : A ≃ₗ[K] Module.Dual K A :=
  LinearEquiv.ofInjectiveOfFinrankEq
    ((LinearMap.mul K A).flip.compr₂ (tr K)) (by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      exact zero_of_tr K fun a => LinearMap.congr_fun hx a)
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm

variable {A} {ι : Type} (b : Basis ι K A)

def partner (i : ι) : A := (dual K A).symm (b.coord i)

theorem coord (x : A) (i : ι) : tr K (x * partner K b i) = b.repr x i :=
  LinearMap.congr_fun ((dual K A).apply_symm_apply (b.coord i)) x


variable [Fintype ι]

theorem partner_mul (x : A) (j : ι) :
    partner K b j * x = ∑ i, b.repr (x * b i) j • partner K b i := by
  apply sub_eq_zero.mp
  apply zero_of_tr K
  intro a
  rw [mul_sub, map_sub, ← mul_assoc, tr_mul K (a * partner K b j),
    ← mul_assoc, coord, Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, coord, smul_eq_mul]
  apply sub_eq_zero.mpr
  have e := congrArg (fun t : A => b.repr (x * t) j) (b.sum_repr a)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  simpa only [mul_comm] using e.symm

theorem contract : ∑ i, partner K b i * b i = 1 := by
  classical
  apply sub_eq_zero.mp
  apply zero_of_tr K
  intro x
  rw [mul_sub, mul_one, map_sub, Finset.mul_sum, map_sum, sub_eq_zero]
  refine Eq.trans ?_ (trace_eq_matrix_trace K b (mulRight K x)).symm
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, tr_mul, ← mul_assoc, coord, Matrix.diag_apply,
    LinearMap.toMatrix_apply, mulRight_apply]

end
end SectionConjecture.LogBound.Kummer.Regular
