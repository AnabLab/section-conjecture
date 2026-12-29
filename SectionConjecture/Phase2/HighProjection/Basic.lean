import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# Basic dimension and rational-point lemmas for high projections

This file collects dimension bounds for irreducible subsets of abelian varieties and
properties of the scheme maps representing endomorphisms. It also supplies rational lifts
of points in images of closed subsets.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.Phase2

open AV

/-- A nonempty irreducible set has nonnegative dimension. -/
theorem topologicalKrullDim_nonneg_of_isIrreducible {T : Type*} [TopologicalSpace T]
    {S : Set T} (h : IsIrreducible S) : 0 ≤ topologicalKrullDim S := by
  have : IrreducibleSpace S := isIrreducible_iff_irreducibleSpace.mp h
  exact Order.krullDim_nonneg_iff.mpr
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ S, isClosed_univ⟩⟩

section Fibers

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

omit [IsAlgClosed k] in
/-- A representing morphism acts on the underlying scheme points as the homomorphism. -/
theorem left_image_of_represented {f : G.Point k →+ G.Point k} {g : G.sch ⟶ G.sch}
    (hg : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g) (y : G.Point k) :
    g.left (image y) = image (f y) := by
  unfold image
  rw [hg]
  rfl

omit [IsAlgClosed k] in
/-- An endomorphism of the scheme of an abelian variety over `k` is proper, so it is closed. -/
theorem isClosedMap_left (g : G.sch ⟶ G.sch) : IsClosedMap g.left := by
  have : IsProper (g.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp _ G.sch.hom
  exact g.left.isClosedMap

/-- A rational point in the image of a closed set lifts to a rational point of the set. -/
theorem exists_point_of_mem_image (g : G.sch ⟶ G.sch) {S : Set G.sch.left} (hS : IsClosed S)
    {b : G.Point k} (hb : image b ∈ g.left '' S) :
    ∃ a : G.Point k, image a ∈ S ∧ g.left (image a) = image b := by
  obtain ⟨x, hx, he⟩ := hb
  obtain ⟨a, ha⟩ := exists_point_of_nonempty (G := G) (U := S ∩ g.left ⁻¹' {image b})
    ⟨x, hx, he⟩ (hS.inter ((isClosed_image b).preimage g.left.continuous)).isLocallyClosed
  exact ⟨a, ha.1, ha.2⟩

omit [IsAlgClosed k] in
/-- An irreducible subset of an abelian variety has finite dimension. -/
theorem exists_nat_eq_topologicalKrullDim {S : Set G.sch.left} (hS : IsIrreducible S) :
    ∃ d : ℕ, topologicalKrullDim S = d := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : WithBot ℕ∞) = G.dim := ⟨_, G.toTC.finrank_tangentSpace_eq_dim⟩
  have hle : topologicalKrullDim S ≤ D := by
    rw [hD, ← Subvariety.whole_dim G]
    exact (Topology.IsEmbedding.inclusion (Set.subset_univ S)).isInducing.topologicalKrullDim_le
  have h0 := topologicalKrullDim_nonneg_of_isIrreducible hS
  generalize topologicalKrullDim S = x at hle h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe, top_le_iff] at hle
      exact absurd hle (ENat.natCast_ne_top D)
    | coe d => exact ⟨d, rfl⟩

end Fibers

end SectionConjecture.Phase2
