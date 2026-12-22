import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Subvariety.Product

/-!
# The slice {P} × U of Proposition 7.4 (`prop:omit`)

The section is a closed immersion. Its map on scheme points also
encodes the desired membership condition for every extension field.
-/

open SAV CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits (pullback pullbackRightPullbackFstIso)
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G B : AbVar k}

variable {L : Type} [Field L] [Algebra k L]

def slice (P : G.Point k) (B : AbVar k) : B.sch ⟶ G.sch ⊗ B.sch :=
  lift (base B ≫ Additive.toMul P) (𝟙 _)

@[simp] theorem slice_fst (P : G.Point k) (B : AbVar k) :
    slice P B ≫ fst G.sch B.sch = base B ≫ Additive.toMul P := lift_fst _ _

@[simp] theorem slice_snd (P : G.Point k) (B : AbVar k) :
    slice P B ≫ snd G.sch B.sch = 𝟙 _ := lift_snd _ _

instance slice_closedImmersion (P : G.Point k) (B : AbVar k) :
    IsClosedImmersion (slice P B).left := by
  have hsep : IsSeparated (snd G.sch B.sch).left := by rw [Over.snd_left]; infer_instance
  have hclosed : IsClosedImmersion ((slice P B).left ≫ (snd G.sch B.sch).left) := by
    rw [← Over.comp_left, slice_snd, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ (snd G.sch B.sch).left

theorem slice_point (P : G.Point k) (y : B.Point L) :
    Additive.toMul y ≫ slice P B =
      Additive.toMul (prodPoint (G.map (Algebra.ofId k L) P) y) := by
  have he : Additive.toMul y ≫ base B = specMap (Algebra.ofId k L) := by
    ext1
    exact (Additive.toMul y).w
  have h := comp_lift (Additive.toMul y) (base B ≫ Additive.toMul P) (𝟙 B.sch)
  rw [← Category.assoc, he, Category.comp_id] at h
  exact h

theorem slice_image (P : G.Point k) (y : B.Point L) :
    (slice P B).left (image y) = image (prodPoint (G.map (Algebra.ofId k L) P) y) :=
  congrArg (fun f : spec k L ⟶ (G.prod B).sch => f.left (default : PrimeSpectrum L))
    (slice_point P y)

@[simp] theorem slice_image_self (P : G.Point k) (y : B.Point k) :
    (slice P B).left (image y) = image (prodPoint P y) := by
  have he := slice_image P y
  rwa [show Algebra.ofId k k = AlgHom.id k k by ext, G.map_id] at he

theorem slice_first (P : G.Point k) (z : B.sch.left) :
    (fst G.sch B.sch).left ((slice P B).left z) = image P := by
  change (slice P B ≫ fst G.sch B.sch).left z = _
  rw [slice_fst]
  exact congrArg (Additive.toMul P).left (Subsingleton.elim (α := PrimeSpectrum k) _ _)

theorem slice_second (P : G.Point k) (z : B.sch.left) :
    (snd G.sch B.sch).left ((slice P B).left z) = z := by
  change (slice P B ≫ snd G.sch B.sch).left z = _
  rw [slice_snd]
  rfl

def sliceSet (P : G.Point k) (U : Set B.sch.left) : Set (G.prod B).sch.left :=
  (slice P B).left '' U

variable {P : G.Point k} {U : Set B.sch.left}

theorem sliceSet_closed (P : G.Point k) (hU : IsClosed U) : IsClosed (sliceSet P U) :=
  (slice P B).left.isClosedEmbedding.isClosedMap _ hU

theorem sliceSet_irreducible (P : G.Point k) (hU : IsIrreducible U) :
    IsIrreducible (sliceSet P U) :=
  hU.image _ (slice P B).left.continuous.continuousOn

theorem sliceSet_dim (P : G.Point k) (U : Set B.sch.left) :
    topologicalKrullDim (sliceSet P U) = topologicalKrullDim U := by
  let f : U → (G.prod B).sch.left := fun x => (slice P B).left x.val
  have hf : Topology.IsEmbedding f :=
    (slice P B).left.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hr : Set.range f = sliceSet P U := Set.range_domRestrict _ _
  rw [← hr]
  exact (IsHomeomorph.topologicalKrullDim_eq _ hf.toHomeomorph.isHomeomorph).symm

theorem mem_sliceSet (P : G.Point k) (y : B.Point L) (U : Set B.sch.left) :
    image (prodPoint (G.map (Algebra.ofId k L) P) y) ∈ sliceSet P U ↔ image y ∈ U := by
  rw [← slice_image]
  constructor
  · rintro ⟨x, hx, he⟩
    exact (slice P B).left.isClosedEmbedding.injective he ▸ hx
  · exact fun h => Set.mem_image_of_mem _ h

theorem mem_sliceSet_self (P : G.Point k) (y : B.Point k) (U : Set B.sch.left) :
    image (prodPoint P y) ∈ sliceSet P U ↔ image y ∈ U := by
  rw [← slice_image_self]
  constructor
  · rintro ⟨x, hx, he⟩
    exact (slice P B).left.isClosedEmbedding.injective he ▸ hx
  · exact fun h => Set.mem_image_of_mem _ h

variable [IsAlgClosed k]

theorem sliceSet_subset {H : Subvariety G} (hP : P ∈ H.points) (U : Set B.sch.left) :
    sliceSet P U ⊆ (H.prodWhole B).carrier := by
  rintro _ ⟨x, _, rfl⟩
  change (fst G.sch B.sch).left ((slice P B).left x) ∈ H.carrier
  rw [slice_first]
  exact hP

omit [IsAlgClosed k] in
theorem mem_sliceSet_iff (P : G.Point k) (U : Set B.sch.left) (z : (G.prod B).Point k) :
    image z ∈ sliceSet P U ↔ ∃ y : B.Point k, image y ∈ U ∧ prodPoint P y = z := by
  constructor
  · rintro ⟨x, hx, h⟩
    have he := congrArg (snd G.sch B.sch).left h
    rw [slice_second, second_image] at he
    exact ⟨(prodEquiv G B k z).2, he ▸ hx, image_injective (G := G.prod B)
      (by rw [← slice_image_self, ← he, h])⟩
  · rintro ⟨y, hy, rfl⟩
    exact (mem_sliceSet_self _ _ _).mpr hy

end
end SectionConjecture.AV
