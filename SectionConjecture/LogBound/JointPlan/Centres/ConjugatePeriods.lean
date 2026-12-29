import SectionConjecture.LogBound.JointPlan.Centres.Lift.Marking

/-!
# Holomorphic periods and their conjugates

Trperiod 1050–1063 and Lemma 14.3. Read the cycle basis on the
abelian quotient in complex Lie coordinates. It gives an invertible
real linear map. The matrix on the weight-one quotient uses those
rows and their conjugates. It is invertible over ℂ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

noncomputable section

open Matrix
open scoped ComplexConjugate

variable {h : ℕ}

/-- A complex matrix with conjugate rows has a kernel stable under
conjugation. In particular any nonzero kernel contains a real vector. -/
theorem isUnit_of_real_kernel (e : Even h) (M : Matrix (Fin h) (Fin h) ℂ)
    (hc : ∀ i j, conj (M i j) = M (swapIndices e i) j)
    (hr : ∀ x : Fin h → ℝ, M *ᵥ (fun i => (x i : ℂ)) = 0 → x = 0) :
    IsUnit M := by
  have hre (z : Fin h → ℂ) (hz : M *ᵥ z = 0) : ∀ i, (z i).re = 0 := by
    have hz' : M *ᵥ (fun i => conj (z i)) = 0 := by
      funext i
      obtain ⟨j, rfl⟩ := (swapIndices e).surjective i
      simpa [mulVec, dotProduct, hc] using congrArg conj (congrFun hz j)
    have add : (fun i => (((z i).re + (z i).re : ℝ) : ℂ)) =
        z + (fun i => conj (z i)) := by
      funext i; apply Complex.ext <;> simp
    have ht := hr (fun i => (z i).re + (z i).re) (by rw [add, mulVec_add, hz, hz', add_zero])
    intro i
    have hi : (z i).re + (z i).re = 0 := congrFun ht i
    linarith
  apply mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hz : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hi : M *ᵥ (Complex.I • (x - y)) = 0 := by rw [mulVec_smul, hz, smul_zero]
  apply sub_eq_zero.mp
  funext i
  apply Complex.ext
  · exact hre _ hz i
  · simpa [sub_eq_zero, eq_comm] using hre _ hi i

private def halves (e : Even h) : Fin (h / 2) ⊕ Fin (h / 2) ≃ Fin h :=
  finSumFinEquiv.trans (finCongr (by simpa only [two_mul] using Nat.two_mul_div_two_of_even e))

private theorem swap_halves (e : Even h) (i) :
    swapIndices e (halves e i) = halves e (Sum.swap i) := by
  change (halves e).permCongr (Equiv.sumComm _ _) (halves e i) = _
  simp [Equiv.sumComm_apply]

variable (e : Even h) (B : (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))

/-- The period matrix on the graded piece, with holomorphic rows
first and antiholomorphic rows second. -/
def periods : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j =>
    let v := B (Pi.single j 1)
    Sum.elim v (fun k => conj (v k)) ((halves e).symm i)

theorem periods_conjugate (i j : Fin h) :
    conj (periods e B i j) = periods e B (swapIndices e i) j := by
  obtain ⟨k, rfl⟩ := (halves e).surjective i
  rw [swap_halves]
  cases k <;> simp [periods]

/-- First half of the rows, in the order of the complex Lie basis. -/
def holomorphic (i : Fin (h / 2)) : Fin h := halves e (.inl i)

theorem holomorphic_iff (j : Fin h) :
    j.val < h / 2 ↔ ∃ i, holomorphic e i = j := by
  obtain ⟨k, rfl⟩ := (halves e).surjective j
  simp only [holomorphic, Equiv.apply_eq_iff_eq]
  cases k <;> simp [halves]

/-- On a real cycle, the first half evaluates exactly the given period map. -/
theorem periods_real (x : Fin h → ℝ) (i : Fin (h / 2)) :
    (periods e B *ᵥ (fun j => (x j : ℂ))) (holomorphic e i) = B x i := by
  have he : ∑ j, x j • (Pi.single j 1 : Fin h → ℝ) = x := by
    classical
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = (∑ j, x j • B (Pi.single j 1)) i := by
      simp [periods, holomorphic, mulVec, dotProduct, Finset.sum_apply,
        Complex.real_smul, mul_comm]
    _ = B x i := by
      simpa only [map_sum, map_smul] using congrArg (fun z => B z i) he

theorem periods_unit : IsUnit (periods e B) := by
  apply isUnit_of_real_kernel e _ (periods_conjugate e B)
  intro x hx
  apply B.injective
  funext i
  rw [← periods_real e B x, hx, map_zero]
  rfl

end
end SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking
