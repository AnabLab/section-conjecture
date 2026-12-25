import SectionConjecture.AbelianVarieties.AffineTorsion

/-!
# Addition in affine coordinates on torsion

At the finite levels of the connected–étale sequence in draft §4
(`splitlocal.tex`, lines 15–23), the two inclusions into the tensor product
of the coordinate algebra with itself give a universal pair of torsion points.
-/

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)

namespace SectionConjecture.AV

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- For the torsion coordinates of `exists_torsion_point_coordinates` in draft §4
(`splitlocal.tex`, lines 15–23), evaluating `d` at a sum of points gives a finite sum
of products of coordinates of the two points, uniformly over all test algebras. -/
theorem exists_torsion_coproduct {m : ℕ} {D : Type} [CommRing D] [Algebra O D]
    (q : ∀ (S : Type) [CommRing S] [Algebra O S],
      (D →ₐ[O] S) ≃ {x : 𝒜.PointOf (algebraMap O S) // m • x = 0})
    (hq : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra O S] [Algebra O S']
      (φ : D →ₐ[O] S) (ψ : S →ₐ[O] S'),
      𝒜.pointMap ψ.toRingHom ψ.comp_algebraMap (q S φ).1 = (q S' (ψ.comp φ)).1)
    (d : D) :
    ∃ (n : ℕ) (b c : Fin n → D), ∀ (S : Type) [CommRing S] [Algebra O S]
      (x y z : D →ₐ[O] S), (q S z).1 = (q S x).1 + (q S y).1 →
      z d = ∑ i, x (b i) * y (c i) := by
  let T := D ⊗[O] D
  let l : D →ₐ[O] T := includeLeft
  let r : D →ₐ[O] T := includeRight
  obtain ⟨u, hu⟩ := (q T).surjective
    ⟨(q T l).1 + (q T r).1, by rw [smul_add, (q T l).2, (q T r).2, add_zero]⟩
  obtain ⟨n, b, c, hd⟩ := TensorProduct.exists_sum_tmul_eq (u d)
  refine ⟨n, b, c, ?_⟩
  intro S _ _ x y z hz
  let ψ : T →ₐ[O] S := productMap x y
  have hl : ψ.comp l = x := Algebra.TensorProduct.productMap_left x y
  have hr : ψ.comp r = y := Algebra.TensorProduct.productMap_right x y
  have h : z = ψ.comp u := by
    apply (q S).injective
    apply Subtype.ext
    rw [hz, ← hq T S u ψ, hu]
    simp only [map_add, hq, hl, hr]
  rw [h, AlgHom.comp_apply, hd, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Algebra.TensorProduct.productMap_apply_tmul x y (b i) (c i)

end SectionConjecture.AV
