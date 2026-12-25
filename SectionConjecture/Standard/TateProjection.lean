import TauCeti.Algebra.Module.Torsion.TateModule

/-!
# Divisibility in the kernel of a Tate module projection

This shift of a compatible system is used both in local Tate duality and in the
finite-level argument for the connected part in draft §4 (`splitlocal.tex`, lines 15–23).
-/

open TauCeti

namespace SectionConjecture.Standard.LocalTate

/-- A point of a Tate module whose image in level `k` vanishes is divisible by `p ^ k`. -/
theorem exists_pow_nsmul_eq_of_proj_eq_zero {p : ℕ} {M : Type*} [AddCommGroup M]
    {x : TateModule p M} {k : ℕ}
    (hx : TateModule.proj k x = 0) : ∃ y : TateModule p M, p ^ k • y = x := by
  refine ⟨TateModule.mk (fun n ↦ ⟨(TateModule.proj (n + k) x : M), ?_⟩) fun n ↦ ?_, ?_⟩
  · rw [AddSubgroup.torsionBy.nsmul_iff]
    have h := TateModule.coe_proj_eq_pow_nsmul x k n
    rw [hx, add_comm] at h
    exact h.symm
  · apply Subtype.ext
    have h := congrArg Subtype.val (TateModule.proj_succ x (n + k))
    rw [tateModuleTransition_apply] at h
    simp only [tateModuleTransition_apply]
    rw [show n + 1 + k = n + k + 1 by omega, h]
  · refine TateModule.ext fun n ↦ Subtype.ext ?_
    rw [map_nsmul, AddSubgroup.coe_nsmul, TateModule.proj_mk]
    exact (TateModule.coe_proj_eq_pow_nsmul x n k).symm

end SectionConjecture.Standard.LocalTate
