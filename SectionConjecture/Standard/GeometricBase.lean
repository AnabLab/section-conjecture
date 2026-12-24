import SectionConjecture.Standard.GeometricTower
import SectionConjecture.PartI.IntrinsicDivisor

namespace SectionConjecture.Standard.GeometricTower

noncomputable section

open IntermediateField
open scoped SectionConjecture.Standard.GeometricTower

variable (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero F]

/-- The fixed field of the kernel of restriction to the constants is the compositum of
the original function field and the algebraic closure of its constants. -/
theorem base_eq_adjoin : base K F = adjoin F (Kbar K F : Set (Ω F)) := by
  have hfix : (adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup = (res K F).ker := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    change (∀ x ∈ adjoin F (Kbar K F : Set (Ω F)), σ • x = x) ↔ _
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    constructor
    · intro h
      exact AlgEquiv.ext fun c ↦ Subtype.ext ((res_apply_coe K F σ c).trans (h c c.2))
    · intro h x hx
      exact (res_apply_coe K F σ ⟨x, hx⟩).symm.trans
        (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩))
  exact (congrArg fixedField hfix).symm.trans (InfiniteGalois.fixedField_fixingSubgroup _)

/-- The base of the unramified geometric tower is a curve function field over the
algebraic closure of the constant field (draft §5, splitglobal.tex l.137–150). -/
theorem isCurveFunctionField_base (hF : IsCurveFunctionField K F) :
    IsCurveFunctionField (Kbar K F) (base K F) := by
  have : CharZero K := ⟨fun a b hab ↦ Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg (algebraMap K F) hab)⟩
  let G : IntermediateField (Kbar K F) (Ω F) :=
    (base K F).toSubfield.toIntermediateField
      (fun a ↦ constants_mem K F a)
  let f := IsScalarTower.toAlgHom K F (Ω F)
  have he : G = adjoin (Kbar K F) (Set.range f) := by
    apply IntermediateField.toSubfield_injective
    change (base K F).toSubfield = _
    have hk : Set.range (algebraMap (Kbar K F) (Ω F)) = (Kbar K F : Set (Ω F)) := by
      ext x
      exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [base_eq_adjoin, adjoin_toSubfield, adjoin_toSubfield, hk, Set.union_comm]
    rfl
  change IsCurveFunctionField (Kbar K F) G
  exact he.symm ▸ isCurve_adjoin_of_algebraic_constants hF f

end

end SectionConjecture.Standard.GeometricTower
