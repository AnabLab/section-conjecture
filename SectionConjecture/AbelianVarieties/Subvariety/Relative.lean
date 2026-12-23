import SectionConjecture.AbelianVarieties.Subvariety.Group

/-!
# Subvarieties of an abelian subvariety

Closed connected subgroups of `A.variety` correspond to those of `G` inside `A`, by pulling
back along and pushing forward by the closed immersion `A.variety → G`. Dimensions and
points correspond as well. This compares the relative abelian Zilber–Pink statement for
`A ⊆ G` (`Inputs.RelativeAbelianZP`) with the absolute one for `A.variety`.
-/

open SAV CategoryTheory AlgebraicGeometry Topology

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

namespace Subvariety

variable (A : Subvariety G)

/-- The closed immersion `A.variety → G` on underlying spaces. -/
abbrev incl : A.variety.sch.left → G.sch.left := A.inclusion.left

theorem isClosedEmbedding_incl : IsClosedEmbedding A.incl :=
  IsClosedImmersion.isClosedEmbedding A.inclusion.left

theorem range_incl : Set.range A.incl = A.carrier := A.range_inclusion

theorem image_embed (y : A.variety.Point k) : image (A.embed y) = A.incl (image y) := rfl

theorem image_embed_mem_image_iff (y : A.variety.Point k) (S : Set A.variety.sch.left) :
    image (A.embed y) ∈ A.incl '' S ↔ image y ∈ S :=
  A.isClosedEmbedding_incl.injective.mem_set_image

/-- A set inside `A` is homeomorphic to its preimage in `A.variety`. -/
def preimageHomeomorph {S : Set G.sch.left} (hS : S ⊆ A.carrier) : (A.incl ⁻¹' S) ≃ₜ S :=
  A.isClosedEmbedding_incl.isEmbedding.homeomorphOfSubsetRange (A.range_incl ▸ hS)

theorem topologicalKrullDim_preimage {S : Set G.sch.left} (hS : S ⊆ A.carrier) :
    topologicalKrullDim (A.incl ⁻¹' S) = topologicalKrullDim S :=
  IsHomeomorph.topologicalKrullDim_eq _ (A.preimageHomeomorph hS).isHomeomorph

theorem isIrreducible_preimage {S : Set G.sch.left} (hS : S ⊆ A.carrier)
    (h : IsIrreducible S) : IsIrreducible (A.incl ⁻¹' S) := by
  rw [isIrreducible_iff_irreducibleSpace] at h ⊢
  exact (A.preimageHomeomorph hS).irreducibleSpace_iff.mpr h

theorem variety_dim : A.variety.dim = A.dim := A.model_dim

/-- The preimage in `A.variety` of a closed connected subgroup of `G` contained in `A`. -/
def restrict (B : Subvariety G) (hB : B.carrier ⊆ A.carrier) : Subvariety A.variety where
  carrier := A.incl ⁻¹' B.carrier
  closed := B.closed.preimage A.isClosedEmbedding_incl.continuous
  connected := by
    have : ConnectedSpace B.carrier := isConnected_iff_connectedSpace.mp B.connected
    exact isConnected_iff_connectedSpace.mpr ((A.preimageHomeomorph hB).connectedSpace_iff.mpr this)
  zero := by
    change A.incl (image 0) ∈ B.carrier
    rw [← image_embed, map_zero]
    exact B.zero
  sub a b ha hb := by
    change A.incl (image (a - b)) ∈ B.carrier
    rw [← image_embed, map_sub]
    exact B.sub _ _ ha hb

theorem mem_restrict_points {B : Subvariety G} (hB : B.carrier ⊆ A.carrier)
    (y : A.variety.Point k) : y ∈ (A.restrict B hB).points ↔ A.embed y ∈ B.points :=
  Iff.rfl

theorem restrict_dim {B : Subvariety G} (hB : B.carrier ⊆ A.carrier) :
    (A.restrict B hB).dim = B.dim :=
  A.topologicalKrullDim_preimage hB

/-- The image in `G` of a closed connected subgroup of `A.variety`. -/
def push (B : Subvariety A.variety) : Subvariety G where
  carrier := A.incl '' B.carrier
  closed := A.isClosedEmbedding_incl.isClosedMap _ B.closed
  connected := B.connected.image _ A.isClosedEmbedding_incl.continuous.continuousOn
  zero := by
    rw [← map_zero A.embed, image_embed]
    exact Set.mem_image_of_mem _ B.zero
  sub a b ha hb := by
    have hA {x : G.Point k} (hx : image x ∈ A.incl '' B.carrier) : ∃ y, A.embed y = x :=
      (A.range_embed x).mpr (A.range_incl ▸ Set.image_subset_range _ _ hx)
    obtain ⟨a, rfl⟩ := hA ha
    obtain ⟨b, rfl⟩ := hA hb
    rw [image_embed_mem_image_iff] at ha hb
    rw [← map_sub, image_embed_mem_image_iff]
    exact B.sub a b ha hb

theorem push_subset (B : Subvariety A.variety) : (A.push B).carrier ⊆ A.carrier :=
  A.range_incl ▸ Set.image_subset_range _ _

theorem embed_mem_push_points (B : Subvariety A.variety) (y : A.variety.Point k) :
    A.embed y ∈ (A.push B).points ↔ y ∈ B.points :=
  A.image_embed_mem_image_iff y B.carrier

theorem push_dim (B : Subvariety A.variety) : (A.push B).dim = B.dim :=
  (IsHomeomorph.topologicalKrullDim_eq _
    (A.isClosedEmbedding_incl.isEmbedding.homeomorphImage B.carrier).isHomeomorph).symm

/-- The image in `G` of a torsion coset of `A.variety`. -/
def pushCoset (C : TorsionCoset A.variety) : TorsionCoset G where
  B := A.push C.B
  τ := A.embed C.τ
  torsion := by
    obtain ⟨n, hn, h⟩ := C.torsion
    exact ⟨n, hn, by rw [← map_nsmul, h, map_zero]⟩

theorem embed_mem_pushCoset_points (C : TorsionCoset A.variety) (y : A.variety.Point k) :
    A.embed y ∈ (A.pushCoset C).points ↔ y ∈ C.points := by
  change A.embed y - A.embed C.τ ∈ (A.push C.B).points ↔ y - C.τ ∈ C.B.points
  rw [← map_sub, embed_mem_push_points]

end Subvariety

end
end SectionConjecture.AV
