import SectionConjecture.AbelianVarieties.ProductLog

/-!
# The joint field of a product point

There is equality with the compositum. In particular no extra parameters
enter the transcendence-degree count of Proposition 7.4.
-/

open SAV TensorProduct
open Algebra.TensorProduct (productMap)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A B : AbVar k}
  {L : Type} [Field L] [Algebra k L]

variable {R S T : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem jointField_le {x : R →ₐ[k] L} {w : T → L} {E : IntermediateField k L} :
    jointField x w ≤ E ↔ (∀ r, x r ∈ E) ∧ ∀ t, w t ∈ E := by
  rw [jointField, IntermediateField.adjoin_le_iff, Set.union_subset_iff,
    Set.range_subset_iff, Set.range_subset_iff]
  rfl

namespace OriginChart

variable {C : OriginChart A} {D : OriginChart B} {x : A.Point L} {y : B.Point L}
  {z : C.R → L} {w : D.R → L} [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

omit [IsTopologicalRing L] in
lemma HasLog.one (hx : C.HasLog x z) : z 1 = 0 := by
  simpa only [map_one] using hx.on_scalars 1

@[simp] lemma HasLog.tmul_one (hx : C.HasLog x z) (hy : D.HasLog y w) (r : C.R) :
    pairDeriv C D hx.linear hy.linear (r ⊗ₜ[k] 1) = z r := by
  rw [pairDeriv_tmul, HasLog.linear_apply, HasLog.linear_apply, hy.one, map_one,
    mul_zero, add_zero, mul_one]

@[simp] lemma HasLog.one_tmul (hx : C.HasLog x z) (hy : D.HasLog y w) (s : D.R) :
    pairDeriv C D hx.linear hy.linear (1 ⊗ₜ[k] s) = w s := by
  rw [pairDeriv_tmul, HasLog.linear_apply, HasLog.linear_apply, hx.one, map_one,
    zero_mul, zero_add, one_mul]

theorem HasLog.jointField_prod (hx : C.HasLog x z) (hy : D.HasLog y w)
    (u : R →ₐ[k] L) (v : S →ₐ[k] L) :
    jointField (productMap u v) (pairDeriv C D hx.linear hy.linear) =
      jointField u z ⊔ jointField v w := by
  let E := jointField u z ⊔ jointField v w
  have hu : jointField u z ≤ E := le_sup_left
  have hv : jointField v w ≤ E := le_sup_right
  obtain ⟨hur, huz⟩ := jointField_le.mp hu
  obtain ⟨hvs, hvw⟩ := jointField_le.mp hv
  apply le_antisymm
  · apply jointField_le.mpr
    constructor
    · intro t
      induction t using TensorProduct.inductionOn with
      | tmul r s => rw [productMap_tmul]; exact E.mul_mem (hur r) (hvs s)
      | add r s hr hs => rw [map_add]; exact E.add_mem hr hs
    · intro t
      induction t using TensorProduct.inductionOn with
      | tmul r s =>
        rw [pairDeriv_tmul, HasLog.linear_apply, HasLog.linear_apply]
        exact E.add_mem (E.mul_mem (huz r) (E.algebraMap_mem (D.origin s)))
          (E.mul_mem (E.algebraMap_mem (C.origin r)) (hvw s))
      | add r s hr hs => rw [map_add]; exact E.add_mem hr hs
  · let F := jointField (productMap u v) (pairDeriv C D hx.linear hy.linear)
    obtain ⟨hf, hg⟩ := jointField_le.mp (le_refl F)
    refine sup_le (jointField_le.mpr ⟨?_, ?_⟩) (jointField_le.mpr ⟨?_, ?_⟩)
    · intro r
      simpa only [productMap_tmul, map_one, mul_one] using hf (r ⊗ₜ[k] 1)
    · intro r
      simpa only [hx.tmul_one hy] using hg (r ⊗ₜ[k] 1)
    · intro s
      simpa only [productMap_tmul, map_one, one_mul] using hf (1 ⊗ₜ[k] s)
    · intro s
      simpa only [hx.one_tmul hy] using hg (1 ⊗ₜ[k] s)

end OriginChart

end
end SectionConjecture.AV
