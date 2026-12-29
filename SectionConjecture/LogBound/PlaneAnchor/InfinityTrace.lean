import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs

/-!
# Euler's trace formula for a monic `AdjoinRoot`

Let `f` be a monic polynomial of degree `d` over a commutative ring `A`, let `B = A[X]/(f)` and
`z = AdjoinRoot.root f`. If `u` inverts `f'(z)` in `B`, then `Tr_{B/A}(z ^ j * u) = [j = d - 1]`
for `j < d` (`infinity_trace`).

The proof goes through the identity `Tr(b) = L(f'(z) b)` (`trace_eq_coeff_derivative_mul`), where
`L(b)` is the coefficient of `X ^ (d - 1)` in the reduced representative `P(b)` of `b`, given by
`AdjoinRoot.modByMonicHom`. It follows from the recursion `P(z b) = X P(b) - L(b) f` and a
telescoping sum over the diagonal of the multiplication matrix in the power basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial

section Helpers

variable {A : Type*} [CommRing A] {f : A[X]} (hf : f.Monic)

/-- The reduced representative `AdjoinRoot.modByMonicHom hf b` has degree below that of `f`. -/
theorem degree_modByMonicHom_lt [Nontrivial A] (b : AdjoinRoot f) :
    (AdjoinRoot.modByMonicHom hf b).degree < f.degree := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [AdjoinRoot.modByMonicHom_mk]
  exact degree_modByMonic_lt p hf

/-- Multiplying by the root shifts the reduced representative and removes the overflow:
`P(z b) = X P(b) - L(b) f`, where `L(b)` is the coefficient of `X ^ (d - 1)` in `P(b)`. -/
theorem modByMonicHom_root_mul [Nontrivial A] (hd : 0 < f.natDegree) (b : AdjoinRoot f) :
    AdjoinRoot.modByMonicHom hf (AdjoinRoot.root f * b) =
      X * AdjoinRoot.modByMonicHom hf b -
        C ((AdjoinRoot.modByMonicHom hf b).coeff (f.natDegree - 1)) * f := by
  have hpd := degree_modByMonicHom_lt hf b
  have hmk : AdjoinRoot.root f * b = AdjoinRoot.mk f (X * AdjoinRoot.modByMonicHom hf b -
      C ((AdjoinRoot.modByMonicHom hf b).coeff (f.natDegree - 1)) * f) := by
    rw [map_sub, map_mul, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero, sub_zero,
      AdjoinRoot.mk_leftInverse hf b]
  rw [hmk, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr]
  rw [degree_eq_natDegree hf.ne_zero, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases eq_or_lt_of_le hm with h | h
  · have hn : f.natDegree - 1 = n := by omega
    rw [hn, ← h, hf.coeff_natDegree, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]
    apply coeff_eq_zero_of_degree_lt
    calc _ < f.degree := hpd
      _ = f.natDegree := degree_eq_natDegree hf.ne_zero
      _ ≤ n := by exact_mod_cast (by omega : f.natDegree ≤ n)

/-- The trace in the power basis: `Tr(b)` is the sum of the diagonal coordinates
`[X ^ i] P(z ^ i b)` for `i < deg f`. -/
theorem trace_eq_sum_coeff (b : AdjoinRoot f) :
    Algebra.trace A (AdjoinRoot f) b = ∑ i ∈ Finset.range f.natDegree,
      (AdjoinRoot.modByMonicHom hf (AdjoinRoot.root f ^ i * b)).coeff i := by
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasisAux' hf), Matrix.trace,
    ← Fin.sum_univ_eq_sum_range
      (fun i => (AdjoinRoot.modByMonicHom hf (AdjoinRoot.root f ^ i * b)).coeff i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : AdjoinRoot.powerBasisAux' hf i = AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, hb, mul_comm]

/-- Euler's trace identity: `Tr(b) = L(f'(z) b)`, where `L(b)` is the coefficient of
`X ^ (d - 1)` in the reduced representative of `b`. -/
theorem trace_eq_coeff_derivative_mul [Nontrivial A] (hd : 0 < f.natDegree)
    (b : AdjoinRoot f) :
    Algebra.trace A (AdjoinRoot f) b =
      (AdjoinRoot.modByMonicHom hf (AdjoinRoot.mk f (derivative f) * b)).coeff
        (f.natDegree - 1) := by
  set d := f.natDegree
  set z := AdjoinRoot.root f
  let P := AdjoinRoot.modByMonicHom hf
  let L : AdjoinRoot f →ₗ[A] A := (lcoeff A (d - 1)).comp P
  let E : ℕ → A := fun i => (P (z ^ i * b)).coeff i
  have hE : ∀ i, E i - E (i + 1) = f.coeff (i + 1) * L (z ^ i * b) := by
    intro i
    simp only [E, L, LinearMap.comp_apply, lcoeff_apply, pow_succ', mul_assoc]
    rw [modByMonicHom_root_mul hf hd, coeff_sub, coeff_X_mul, coeff_C_mul]
    ring
  have hEd : E d = 0 := by
    apply coeff_eq_zero_of_degree_lt
    calc _ < f.degree := degree_modByMonicHom_lt hf _
      _ = d := degree_eq_natDegree hf.ne_zero
  have hder : AdjoinRoot.mk f (derivative f) =
      ∑ i ∈ Finset.range d, (f.coeff (i + 1) * (i + 1)) • z ^ i := by
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range' (natDegree_derivative_lt hd.ne')]
    simp only [coeff_derivative]
    rfl
  have htel : ∑ i ∈ Finset.range d, ((i : A) * E i - ((i + 1 : ℕ) : A) * E (i + 1)) = 0 := by
    rw [Finset.sum_range_sub' (fun i => (i : A) * E i)]
    simp [hEd]
  calc Algebra.trace A (AdjoinRoot f) b = ∑ i ∈ Finset.range d, E i := trace_eq_sum_coeff hf b
    _ = ∑ i ∈ Finset.range d, ((i : A) + 1) * (E i - E (i + 1)) := by
      rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← htel]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    _ = ∑ i ∈ Finset.range d, (f.coeff (i + 1) * (i + 1)) * L (z ^ i * b) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hE]
      ring
    _ = L (AdjoinRoot.mk f (derivative f) * b) := by
      rw [hder, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]

end Helpers

/-- Trace of z^j / f'(z) in the monic algebra at infinity.
The explicit inverse also works over a truncated parameter ring. -/
theorem infinity_trace {A : Type*} [CommRing A] (f : Polynomial A) (hf : f.Monic)
    (u : AdjoinRoot f) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (j : ℕ) (hj : j < f.natDegree) :
    Algebra.trace A (AdjoinRoot f) (AdjoinRoot.root f ^ j * u) =
      if j = f.natDegree - 1 then 1 else 0 := by
  nontriviality A
  rw [trace_eq_coeff_derivative_mul hf (by omega), mul_left_comm, hu, mul_one]
  have hX : AdjoinRoot.root f ^ j = AdjoinRoot.mk f (X ^ j) := by
    rw [map_pow, AdjoinRoot.mk_X]
  rw [hX, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).mpr, coeff_X_pow]
  · exact if_congr eq_comm rfl rfl
  · rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hj

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
