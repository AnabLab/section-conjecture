import Mathlib.RingTheory.Valuation.RamificationGroup

/-! # Decomposition and inertia at a valuation subring -/

namespace SectionConjecture

open ValuationSubring IsLocalRing
open scoped Pointwise

/-- An element of the decomposition group is inertial iff it moves every integral element by a
nonunit. -/
theorem mem_inertiaSubgroup_iff_sub_mem_nonunits {E L : Type*}
    [Field E] [Field L] [Algebra E L] {W : ValuationSubring L}
    (τ : decompositionSubgroup E W) :
    τ ∈ inertiaSubgroup E W ↔ ∀ x : W, τ.val (x : L) - (x : L) ∈ W.nonunits := by
  rw [inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff]
  constructor
  · intro h x
    have hx : residue W (τ • x) = residue W x := by
      rw [ResidueField.residue_smul]
      exact h (residue W x)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff] at hx
    exact hx
  · intro h x
    obtain ⟨y, rfl⟩ := residue_surjective x
    change τ • residue W y = residue W y
    rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    exact h y

namespace Standard.InertiaFieldUnramified

/-- An automorphism `τ` with `τ y ∈ W ↔ y ∈ W` for all `y` lies in the decomposition group. -/
theorem mem_decompositionSubgroup_of_forall_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {W : ValuationSubring L} {τ : L ≃ₐ[K] L} (h : ∀ x, τ x ∈ W ↔ x ∈ W) :
    τ ∈ W.decompositionSubgroup K := by
  refine MulAction.mem_stabilizer_iff.mpr ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h]
  change τ (τ.symm x) ∈ W ↔ _
  rw [AlgEquiv.apply_symm_apply]

end Standard.InertiaFieldUnramified

end SectionConjecture
