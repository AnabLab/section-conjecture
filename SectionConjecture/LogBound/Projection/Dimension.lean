import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.PartI.CyclicDim
import SectionConjecture.LogBound.Kummer

/-!
# Bounding the dimension at specializations, §11

It suffices to express a nonzero multiple of the original point in
the image of a homomorphism from a variety of the specified dimension.
Its whole orbit of multiples then lies in a fixed closed image. No
assertion about descent of a connected cyclic closure is needed.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A B G : AbVar k}

theorem image_zsmul (x : G.Point K) (n : ℤ) :
    image (n • x) = ((𝟙 G.sch) ^ n).left (image x) := by
  have h : Additive.toMul (n • x) = Additive.toMul x ≫ (𝟙 G.sch) ^ n := by
    rw [GrpObj.comp_zpow, Category.comp_id]
    rfl
  unfold image
  rw [h]
  rfl

theorem cyclicDim_of_multiple {x : G.Point K} {y : G.Point k}
    (hy : image x ⤳ image y) {a N : ℕ} (hN : 0 < N)
    {f : A.Point K →+ G.Point K} (hf : Represented f)
    (ha : topologicalKrullDim A.sch.left ≤ (a : WithBot ℕ∞))
    {z : A.Point K} (hz : f z = N • x) :
    cyclicDim y ≤ (a : WithBot ℕ∞) := by
  obtain ⟨g, hg⟩ := hf
  have hp : IsProper (g.left ≫ G.sch.hom) := by rw [g.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ G.sch.hom
  have hc := g.left.isClosedMap
  rw [cyclicDim_eq]
  refine (topologicalKrullDim_cyclicClosure_le y hN hc.isClosed_range ?_).trans
    (topologicalKrullDim_range g.left.continuous hc ha)
  intro q
  have h : image (q • (N • x)) ⤳ image (q • (N • y)) := by
    rw [← natCast_zsmul x N, ← natCast_zsmul y N]
    simp only [image_zsmul]
    exact (hy.map ((𝟙 G.sch) ^ (N : ℤ)).left.continuous).map ((𝟙 G.sch) ^ q).left.continuous
  apply h.mem_closed hc.isClosed_range
  rw [← hz, ← map_zsmul]
  refine ⟨image (q • z), ?_⟩
  unfold image
  rw [hg]
  rfl

end
end SectionConjecture.AV

open Filter SAV CategoryTheory AlgebraicGeometry IntermediateField

namespace SectionConjecture.LogBound.Counterexample.Coordinates

open AV

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}

theorem Prepared.boundedAt {d : c.Prepared u} {a j N : ℕ} (hN : 0 < N)
    {A : AbVar k} {f : A.Point ℂ_[p] →+ G.Point ℂ_[p]} (hf : Represented f)
    (ha : topologicalKrullDim A.sch.left ≤ (a : WithBot ℕ∞))
    {z : A.Point ℂ_[p]}
    (hz : f z = N • G.map (d.model.graph j).val (d.abelian j)) :
    d.BoundedAt a j := by
  intro b hb
  refine cyclicDim_of_multiple ?_ hN hf ha hz
  rwa [image_map]

end
end SectionConjecture.LogBound.Counterexample.Coordinates
