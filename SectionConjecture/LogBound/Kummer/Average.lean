import SectionConjecture.LogBound.Kummer.TracePairing

/-!
# The projection used after (11.4) (`eq:matrix`)

For any representation of a finite-dimensional semisimple algebra
in characteristic zero, the regular trace-dual basis gives an explicit
map into the commutant. It preserves the trace of a rank-one operator,
and in fact every trace. No choice of splitting field is required.
-/

open Module LinearMap

namespace SectionConjecture.LogBound.Kummer.Regular

noncomputable section

variable {K A B ι : Type} [Field K] [Ring A] [Algebra K A]
  [CharZero K] [Module.Finite K A] [IsSemisimpleRing A]
  [Ring B] [Algebra K B] [Fintype ι] (b : Basis ι K A)
  (f : A →ₐ[K] B)

/-- Averaging with the regular trace-dual basis. -/
def average (X : B) : B := ∑ i, f (b i) * X * f (partner K b i)

theorem commute (X : B) (x : A) : f x * average b f X = average b f X * f x := by
  unfold average
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, b.repr (x * b i) j • (f (b j) * X * f (partner K b i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← mul_assoc, ← mul_assoc, ← map_mul, ← b.sum_repr (x * b i)]
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← map_mul, partner_mul K b]
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]

variable {V : Type} [AddCommGroup V] [Module K V]

theorem trace_average (g : A →ₐ[K] Module.End K V) (X : Module.End K V) :
    trace K V (average b g X) = trace K V X := by
  unfold average
  rw [map_sum]
  calc
    _ = ∑ i, trace K V (g (partner K b i * b i) * X) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_comm, ← mul_assoc, map_mul g]
    _ = _ := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum, contract, map_one, one_mul]

end
end SectionConjecture.LogBound.Kummer.Regular
