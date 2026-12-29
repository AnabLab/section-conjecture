import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Finite affine restrictions of projective maps

Detect the inverse image of an open subscheme on rational points over
an algebraically closed field, then use properness after restriction.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] [IsAlgClosed k] {C X V W : SchFT k}

/-- Two open subsets on a complex fibre agree once they agree on its closed points. -/
private theorem opens_eq (U U' : C.X.Opens) (h : ∀ x : C.ratPt,
    x.val.support ∈ U ↔ x.val.support ∈ U') : U = U' := by
  have sub (A B : C.X.Opens) (he : ∀ x : C.ratPt, x.val.support ∈ A → x.val.support ∈ B) :
      A ≤ B := by
    intro z hz
    by_contra hn
    obtain ⟨x, ha, hb⟩ := SFT.exists_ratPt_mem (X := C)
      (Z := (A : Set C.X) ∩ (B : Set C.X)ᶜ) ⟨z, hz, hn⟩
      (A.isOpen.isLocallyClosed.inter B.isOpen.isClosed_compl.isLocallyClosed)
    exact hb (he x ha)
  exact le_antisymm (sub U U' fun x => (h x).mp) (sub U' U fun x => (h x).mpr)

/-- Restrict to an affine open whose preimage is also affine. -/
theorem finite_patch (q : C ⟶ X) (j : V ⟶ C) (i : W ⟶ X)
    [IsProper C.π] [IsAffine V.X] [IsAffine W.X]
    [IsOpenImmersion j.hom] [IsOpenImmersion i.hom]
    (hit : ∀ x : C.ratPt, q.pt x ∈ Set.range i.pt ↔ x ∈ Set.range j.pt) :
    ∃ g : V ⟶ W, g ≫ i = j ≫ q ∧ g.hom.appTop.hom.Finite := by
  have op : q.hom ⁻¹ᵁ i.hom.opensRange = j.hom.opensRange := by
    apply opens_eq (C := C)
    intro x
    exact ((i.ratPt_mem_range (q.pt x)).symm.trans (hit x)).trans (j.ratPt_mem_range x)
  have sub : Set.range (j.hom ≫ q.hom) ⊆ Set.range i.hom := by
    rintro _ ⟨x, rfl⟩
    change j.hom x ∈ q.hom ⁻¹ᵁ i.hom.opensRange
    rw [op]
    exact Set.mem_range_self x
  let f := IsOpenImmersion.lift i.hom (j.hom ≫ q.hom) sub
  have fac : f ≫ i.hom = j.hom ≫ q.hom := IsOpenImmersion.lift_fac _ _ _
  have cart := IsOpenImmersion.isPullback f j.hom i.hom q.hom fac.symm op
  have : IsProper (q.hom ≫ X.π) := by rw [q.over]; infer_instance
  have : IsProper q.hom := IsProper.of_comp q.hom X.π
  have : IsProper f := MorphismProperty.of_isPullback cart.flip inferInstance
  refine ⟨⟨f, by rw [← i.over, ← Category.assoc, fac, Category.assoc, q.over, j.over]⟩,
    SFT.Hom.ext fac, RingHom.finite_iff_isIntegral_and_finiteType.mpr
      ⟨isIntegral_appTop_of_universallyClosed f, ?_⟩⟩
  change f.appTop.hom.FiniteType
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)

end SectionConjecture.LogBound.PlaneAnchor.Relative
