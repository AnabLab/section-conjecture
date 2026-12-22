import SectionConjecture.AbelianVarieties.ProductChart
import SectionConjecture.AbelianVarieties.MordellWeil

/-!
# Logarithms on products

The logarithm of a product point is computed by the ordinary product
rule on its tensor coordinate ring. The proof uses the same factorial
subsequence in the two factors, as required in Proposition 7.4.
-/

open SAV TensorProduct Filter Topology
open Algebra.TensorProduct (productMap)

namespace SectionConjecture.AV.OriginChart

noncomputable section

variable {k : Type} [Field k] {A B : AbVar k}
  {L : Type} [Field L] [Algebra k L]
  {C : OriginChart A} {D : OriginChart B}
  {x : A.Point L} {y : B.Point L} {z : C.R → L} {w : D.R → L}

theorem atZero_tmul (C : OriginChart A) (D : OriginChart B) (r : C.R) (s : D.R) :
    (C.prod D).atZero L (r ⊗ₜ[k] s) = C.atZero L r * D.atZero L s := by
  change algebraMap k L (productMap C.origin D.origin (r ⊗ₜ[k] s)) = _
  rw [productMap_tmul, map_mul]
  rfl

/-- Bilinear product rule on functions in the two factors. -/
def pairDeriv (C : OriginChart A) (D : OriginChart B)
    (a : C.R →ₗ[k] L) (b : D.R →ₗ[k] L) : C.R ⊗[k] D.R →ₗ[k] L :=
  TensorProduct.lift ((LinearMap.mul k L).compl₁₂ a (D.atZero L).toLinearMap +
    (LinearMap.mul k L).compl₁₂ (C.atZero L).toLinearMap b)

@[simp] lemma pairDeriv_tmul (a : C.R →ₗ[k] L) (b : D.R →ₗ[k] L) (r : C.R) (s : D.R) :
    pairDeriv C D a b (r ⊗ₜ[k] s) =
      a r * D.atZero L s + C.atZero L r * b s := by
  rw [pairDeriv, TensorProduct.lift.tmul]
  rfl

variable [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

/-- Combining two logarithms in the product origin chart. -/
theorem HasLog.prod (hx : C.HasLog x z) (hy : D.HasLog y w) :
    (C.prod D).HasLog (prodPoint x y) (pairDeriv C D hx.linear hy.linear) := by
  obtain ⟨u, hu, huz⟩ := show C.HasLog x z from hx
  obtain ⟨v, hv, hvw⟩ := show D.HasLog y w from hy
  refine ⟨fun n => productMap (u n) (v n), ?_, ?_⟩
  · filter_upwards [hu, hv] with n hn hn'
    exact (Chart.prod_point _ _ (u n) (v n)).trans
      (by rw [hn, hn', prodPoint_smul])
  · change ∀ t : C.R ⊗[k] D.R,
      Tendsto (fun n => productMap (u n) (v n) t) atTop (𝓝 ((C.prod D).atZero L t)) ∧
      Tendsto (fun n => (productMap (u n) (v n) t - (C.prod D).atZero L t) / (n.factorial : L))
        atTop (𝓝 (pairDeriv C D hx.linear hy.linear t))
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r s =>
      simp only [productMap_tmul, atZero_tmul, pairDeriv_tmul, HasLog.linear_apply]
      refine ⟨(huz r).1.mul (hvw s).1, ?_⟩
      have he := ((huz r).2.mul (hvw s).1).add
        ((tendsto_const_nhds (x := C.atZero L r)).mul (hvw s).2)
      refine he.congr' ?_
      filter_upwards with n
      ring
    | add r s hr hs =>
      have h0 : (C.prod D).atZero L (r + s) =
          (C.prod D).atZero L r + (C.prod D).atZero L s := map_add ((C.prod D).atZero L) r s
      simp only [h0, map_add]
      refine ⟨hr.1.add hs.1, (hr.2.add hs.2).congr' ?_⟩
      filter_upwards with n
      ring

end
end SectionConjecture.AV.OriginChart
