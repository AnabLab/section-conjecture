import SectionConjecture.LogBound.TraceRows.Fixed
import SectionConjecture.LogBound.JointPlan.Locations

/-!
# The trace grid at one embedding

Proposition 12.1 and Lemma 22.4. Relate the actual labelling
of the whole period grid to the lifts in Theorem 22.3.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open Trace JointPlan

variable {I : Type} {g m : ℕ} (B : Trace.Basis g)

/-- Project the Lie coordinates modulo the given basis of periods. -/
def project (x : Space g) : UnitAddTorus (Fin (2 * g)) :=
  fun j => ((B.symm x j : ℝ) : AddCircle (1 : ℝ))

/-- Representatives of a single point differ by a period. -/
theorem differs {x y : Space g} (h : project B x = project B y) :
    ∃ n : Fin (2 * g) → ℤ, x + Trace.period B n = y := by
  have he : ∀ j, ∃ n : ℤ, n • (1 : ℝ) = B.symm y j - B.symm x j := by
    intro j
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, sub_eq_zero]
    exact congrFun h.symm j
  choose n hn using he
  refine ⟨n, ?_⟩
  apply B.symm.injective
  rw [map_add, Trace.period, B.symm_apply_apply]
  funext j
  rw [Pi.add_apply]
  have h' : (n j : ℝ) = B.symm y j - B.symm x j := by simpa using hn j
  rw [h', add_sub_cancel]

/-- At each fixed embedding, the translated grid is precisely
the list of lifted points in the trace formula. The base lift
and the bijection can both depend on the embedding. -/
theorem enumerate {x : I → UnitAddTorus (Fin (2 * g))} (hm : 0 < m)
    (h : Grid m x) :
    ∃ (a : Space g) (e : I ≃ Index g m), ∀ i, project B (Trace.lift B m a (e i)) = x i := by
  obtain ⟨a, e, hx⟩ := h
  let y : Fin (2 * g) → ℝ := fun j => (AddCircle.equivIoc (1 : ℝ) 0 (a j)).val
  have hy (j) : (y j : AddCircle (1 : ℝ)) = a j := AddCircle.coe_equivIoc
  refine ⟨(m : ℝ) • B y, e, fun i => ?_⟩
  funext j
  rw [hx, ← hy j, ← AddCircle.coe_add]
  change (↑(B.symm (Trace.lift B m _ _) j) : AddCircle (1 : ℝ)) = _
  congr 1
  rw [Trace.lift, map_smul, map_add, map_smul, B.symm_apply_apply, B.symm_apply_apply,
    Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end
end SectionConjecture.LogBound.TraceRows
