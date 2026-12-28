import SectionConjecture.LogBound.PlaneAnchor.InfinityTrace
import SectionConjecture.LogBound.PlaneAnchor.FaceMatrix

/-! # Trace coordinates for the residue at infinity

For z a root of f and u inverse to f'(z), the correction columns have
residues −z^j u. The full trace matrix detects vanishing in the monic
algebra, including over a nonreduced parameter ring. The shorter matrix
with moments 1,…,d−1 tests and corrects elements of trace zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial Matrix

variable {A : Type*} [CommRing A]

/-- The sign comes from dx = −du/u² in the opposite chart. -/
def poleTerm (f : A[X]) (u : AdjoinRoot f) (j : ℕ) : AdjoinRoot f :=
  -(AdjoinRoot.root f ^ j * u)

/-- Trace tests starting at exponent s. -/
def poleMoments (f : A[X]) (s n : ℕ) (b : AdjoinRoot f) : Fin n → A :=
  fun i => Algebra.trace A (AdjoinRoot f) (AdjoinRoot.root f ^ (i.val + s) * b)

/-- Use the same test for the full power basis and for the shorter list. -/
def poleMatrix (f : A[X]) (u : AdjoinRoot f) (s n : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => poleMoments f s n (poleTerm f u j.val) i

variable {f : A[X]} {u : AdjoinRoot f} {s n : ℕ}

/-- Reading the moments of a linear combination is multiplication by
the matrix of the same moments on the individual columns. -/
theorem poleMoments_sum (c : Fin n → A) :
    poleMoments f s n (∑ j, c j • poleTerm f u j.val) = poleMatrix f u s n *ᵥ c := by
  funext i
  simp only [poleMoments, poleMatrix, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The first n anti-diagonals are prescribed by Euler's trace formula. -/
theorem poleMatrix_low (hf : f.Monic) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (hn : n + s = f.natDegree) (i j : Fin n) (hij : i.val + j.val < n) :
    poleMatrix f u s n i j = if i.val + j.val + 1 = n then -1 else 0 := by
  change Algebra.trace A (AdjoinRoot f)
    (AdjoinRoot.root f ^ (i.val + s) * -(AdjoinRoot.root f ^ j.val * u)) = _
  rw [mul_neg, ← mul_assoc, ← pow_add, map_neg, infinity_trace _ hf u hu _ (by omega)]
  split_ifs <;> first | rfl | exact neg_zero | omega

/-- In particular both matrices have invertible determinant. -/
theorem poleMatrix_unit (hf : f.Monic) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (hn : n + s = f.natDegree) :
    IsUnit (poleMatrix f u s n).det :=
  isUnit_det_of_antidiagonal (poleMatrix_low hf hu hn)

/-- No choice of roots in a splitting ring is needed to detect vanishing. -/
theorem poleMoments_detect (hf : f.Monic) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (b : AdjoinRoot f) (hz : poleMoments f 0 f.natDegree b = 0) : b = 0 := by
  obtain ⟨v, hv⟩ := (IsUnit.of_mul_eq_one_right _ hu).neg
  let b₀ : Module.Basis (Fin f.natDegree) A (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  let B := b₀.map (Units.mulLeftLinearEquiv A _ v)
  have hb (j : Fin f.natDegree) : B j = poleTerm f u j.val := by
    have hz' : b₀ j = AdjoinRoot.root f ^ j.val := (AdjoinRoot.powerBasis' hf).basis_eq_pow j
    unfold B
    rw [Module.Basis.map_apply, Units.mulLeftLinearEquiv_apply, hv,
      hz', neg_mul, mul_comm]
    rfl
  let c : Fin f.natDegree → A := fun i => B.repr b i
  have he : ∑ j, c j • poleTerm f u j.val = b := by
    simpa only [hb] using B.sum_repr b
  have hu' := (isUnit_iff_isUnit_det _).mpr (poleMatrix_unit hf hu (Nat.add_zero f.natDegree))
  have hc : c = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hu'
    rw [← poleMoments_sum, he, hz, mulVec_zero]
  rw [← he, hc]
  simp

/-- When total residue is zero the remaining d−1 tests suffice. -/
theorem poleMoments_detect_tail (hf : f.Monic) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (hn : n + 1 = f.natDegree) (b : AdjoinRoot f)
    (h0 : Algebra.trace A (AdjoinRoot f) b = 0) (hz : poleMoments f 1 n b = 0) : b = 0 := by
  apply poleMoments_detect hf hu
  funext i
  rcases i with ⟨_ | j, h⟩
  · simpa [poleMoments] using h0
  · exact congrFun hz ⟨j, by omega⟩

/-- Compute the correction coefficients by the shorter trace matrix.
If all the tested moments vanish on a face cut out by w, the correction
coefficients vanish there as well. -/
theorem pole_correction (hf : f.Monic) (hu : AdjoinRoot.mk f (derivative f) * u = 1)
    (hn : n + 1 = f.natDegree) (b : AdjoinRoot f)
    (h0 : Algebra.trace A (AdjoinRoot f) b = 0) :
    let c := (poleMatrix f u 1 n)⁻¹ *ᵥ poleMoments f 1 n b
    b = ∑ j, c j • poleTerm f u j.val ∧
      ∀ w : A, (∀ i, w ∣ poleMoments f 1 n b i) → ∀ i, w ∣ c i := by
  intro c
  constructor
  · apply sub_eq_zero.mp
    apply poleMoments_detect_tail hf hu hn
    · rw [map_sub, h0, map_sum]
      have hz (j : Fin n) : Algebra.trace A (AdjoinRoot f) (c j • poleTerm f u j.val) = 0 := by
        rw [map_smul, poleTerm, map_neg, infinity_trace f hf u hu _ (by omega),
          ite_eq_right (by omega), neg_zero, smul_zero]
      simp only [hz, Finset.sum_const_zero, sub_zero]
    · have h : poleMoments f 1 n (∑ j, c j • poleTerm f u j.val) = poleMoments f 1 n b := by
        rw [poleMoments_sum]
        unfold c
        rw [mulVec_mulVec, mul_nonsing_inv _ (poleMatrix_unit hf hu hn), one_mulVec]
      funext i
      simpa only [poleMoments, mul_sub, map_sub, Pi.zero_apply, sub_eq_zero] using
        (congrFun h i).symm
  · intro w hw i
    change w ∣ ∑ j, (poleMatrix f u 1 n)⁻¹ i j * poleMoments f 1 n b j
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hw j) _

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
