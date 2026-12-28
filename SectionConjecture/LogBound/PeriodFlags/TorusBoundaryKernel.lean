import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The kernel of the common path quotient

Trperiod 1035–1157. The matrix `torusTotal` sends the loop column of the
`j`-th Kummer pair to the `j`-th loop coordinate and every path column to
the common path coordinate. It is onto, and its kernel is spanned by the
differences of path columns.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker

variable {h : ℕ}

theorem torusTotal_mulVec_inr (v : Fin h × Fin 2 → ℚ) (j : Fin h) :
    (torusTotal h *ᵥ v) (Sum.inr j) = v (j, 0) := by
  simp [torusTotal, torusColumn, Matrix.mulVec, _root_.dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two]

theorem torusTotal_mulVec_inl (v : Fin h × Fin 2 → ℚ) (u : Unit) :
    (torusTotal h *ᵥ v) (Sum.inl u) = ∑ j, v (j, 1) := by
  simp [torusTotal, torusColumn, Matrix.mulVec, _root_.dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Identifying the path columns has precisely the stated kernel. -/
theorem torus_boundary_kernel {h : ℕ} (a : Fin h) :
    Surjective (torusTotal h).mulVec ∧
    (torusTotal h).mulVecLin.ker =
      Submodule.span ℚ (Set.range fun j : Fin h =>
        Pi.single (j, (1 : Fin 2)) (1 : ℚ) - Pi.single (a, (1 : Fin 2)) 1) := by
  refine ⟨fun w => ⟨fun q => if q.2 = 0 then w (Sum.inr q.1)
      else if q.1 = a then w (Sum.inl ()) else 0, ?_⟩, ?_⟩
  · funext i
    rcases i with u | j
    · simp [torusTotal_mulVec_inl]
    · simp [torusTotal_mulVec_inr]
  · apply le_antisymm
    · intro v hv
      have h0 (j : Fin h) : v (j, 0) = 0 := by
        simpa [torusTotal_mulVec_inr] using congrFun (LinearMap.mem_ker.mp hv) (Sum.inr j)
      have h1 : ∑ j, v (j, 1) = 0 := by
        simpa [torusTotal_mulVec_inl] using congrFun (LinearMap.mem_ker.mp hv) (Sum.inl ())
      have hv' : v = ∑ j, v (j, 1) •
          (Pi.single (j, (1 : Fin 2)) (1 : ℚ) - Pi.single (a, (1 : Fin 2)) 1) := by
        funext q
        rcases q with ⟨j, p⟩
        fin_cases p
        · simp [h0]
        · simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, h1]
      rw [hv']
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext i
      rcases i with u | k
      · simp [torusTotal_mulVec_inl, Pi.single_apply]
      · simp [torusTotal_mulVec_inr]

end
end SectionConjecture.LogBound.PeriodFlags
