import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension

/-!
# The ambient subgroup H × B in Proposition 7.4 (`prop:omit`)

We use a pullback of the closed immersion of H. Its image consists
of precisely the points with first projection in H.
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

theorem first_image (z : (G.prod B).Point L) :
    (fst G.sch B.sch).left (image z) = image (prodEquiv G B L z).1 := rfl

theorem second_image (z : (G.prod B).Point L) :
    (snd G.sch B.sch).left (image z) = image (prodEquiv G B L z).2 := rfl

@[simp] theorem first_image_prodPoint (x : G.Point L) (y : B.Point L) :
    (fst G.sch B.sch).left (image (prodPoint x y)) = image x := by
  rw [first_image, prodEquiv_prodPoint]

@[simp] theorem second_image_prodPoint (x : G.Point L) (y : B.Point L) :
    (snd G.sch B.sch).left (image (prodPoint x y)) = image y := by
  rw [second_image, prodEquiv_prodPoint]

namespace Subvariety

variable (H : Subvariety G) (B : AbVar k)

def prodCarrier : Set (G.prod B).sch.left := (fst G.sch B.sch).left ⁻¹' H.carrier

def prodHomeomorph : (H.model ⊗ B.sch).left ≃ₜ H.prodCarrier B := by
  let f := pullback.fst G.sch.hom B.sch.hom
  let g := pullback.snd H.inclusion.left f
  have hr : Set.range g = H.prodCarrier B := by
    rw [show g = pullback.snd H.inclusion.left f from rfl, Scheme.Pullback.range_snd,
      H.range_inclusion]
    rfl
  let e := pullbackRightPullbackFstIso G.sch.hom B.sch.hom H.inclusion.left
  exact e.inv.homeomorph.trans ((IsClosedImmersion.isClosedEmbedding g).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr))

variable [IsAlgClosed k]

theorem prodCarrier_irreducible : IsIrreducible (H.prodCarrier B) :=
  isIrreducible_iff_irreducibleSpace.mpr ((H.prodHomeomorph B).irreducibleSpace_iff.mp inferInstance)

/-- Product of H with the full abelian variety B, as a subgroup of G × B. -/
def prodWhole : Subvariety (G.prod B) where
  carrier := H.prodCarrier B
  closed := H.closed.preimage (fst G.sch B.sch).left.continuous
  connected := (H.prodCarrier_irreducible B).isConnected
  zero := by
    change (fst G.sch B.sch).left (image (0 : (G.prod B).Point k)) ∈ H.carrier
    rw [first_image, map_zero]
    exact H.zero
  sub a b ha hb := by
    change (fst G.sch B.sch).left (image a) ∈ H.carrier at ha
    change (fst G.sch B.sch).left (image b) ∈ H.carrier at hb
    change (fst G.sch B.sch).left (image (a - b)) ∈ H.carrier
    rw [first_image] at ha hb
    rw [first_image, map_sub]
    exact H.sub _ _ ha hb

@[simp] theorem prodWhole_dim : (H.prodWhole B).dim = H.dim + B.dim :=
  ((IsHomeomorph.topologicalKrullDim_eq _ (H.prodHomeomorph B).isHomeomorph).symm).trans
    (H.model_prod_dim B)

variable {B}

@[simp] theorem mem_prodWhole (x : G.Point L) (y : B.Point L) :
    image (prodPoint x y) ∈ (H.prodWhole B).carrier ↔ image x ∈ H.carrier := by
  change (fst G.sch B.sch).left (image (prodPoint x y)) ∈ H.carrier ↔ _
  rw [first_image_prodPoint]

end Subvariety

end
end SectionConjecture.AV
