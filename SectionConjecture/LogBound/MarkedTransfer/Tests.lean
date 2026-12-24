import OAI.ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram
import SectionConjecture.LogBound.Extension.Geometric

/-!
# Finite tests for projected points

For (12.4)–(12.5), a change of the embedding of the ambient
ground field need not fix all the constants in that field.
Descend the source map using the finite coefficient diagram
and EGA IV 8.8.2(i).
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open CategoryTheory AlgebraicGeometry Limits SAV
open OAI.ArithmeticGeometry.Descent.CMVariety.FiniteCoefficientDiagram.Abelian

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

private theorem restrict_eq {L : Type} [CommRing L] (u v : R →+* L)
    (s : Finset R) (h : u.comp (algebraMap F R) = v.comp (algebraMap F R))
    (hs : ∀ z ∈ s, u z = v z) :
    u.comp (finiteCoefficientAlgebra F R s).val.toRingHom =
      v.comp (finiteCoefficientAlgebra F R s).val.toRingHom := by
  apply RingHom.ext
  rintro ⟨r, hr⟩
  change u r = v r
  change r ∈ Algebra.adjoin F (s : Set R) at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap c => exact DFunLike.congr_fun h c
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- On the whole affine source, finitely many scalar readings
determine the image in any target locally of finite presentation.
The tests work at all points and under arbitrary changes of
the extension field which agree on the ground field. -/
theorem controls {X : Scheme} (π : X ⟶ Spec (.of F)) [LocallyOfFinitePresentation π]
    (f : Spec (.of R) ⟶ X) (hf : f ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F R))) :
    ∃ s : Finset R, ∀ {L : Type} [CommRing L] (u v : R →+* L),
      u.comp (algebraMap F R) = v.comp (algebraMap F R) →
      (∀ z ∈ s, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ f = Spec.map (CommRingCat.ofHom v) ≫ f := by
  have hc (s : (Finset R)ᵒᵖ) : CompactSpace ((finiteCoefficientSchemeDiagram F R).obj s) :=
    inferInstanceAs (CompactSpace (Spec (.of (finiteCoefficientAlgebra F R s.unop))))
  have hq (s : (Finset R)ᵒᵖ) : QuasiSeparatedSpace ((finiteCoefficientSchemeDiagram F R).obj s) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (finiteCoefficientAlgebra F R s.unop))))
  obtain ⟨s, a, ha, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (finiteCoefficientSchemeDiagram F R) (finiteCoefficientStructure F R) π
    (finiteCoefficientSchemeCone F R) (finiteCoefficientSchemeConeIsLimit F R) f (by
      apply NatTrans.ext
      funext i
      exact (finiteCoefficientSchemeCone_structure F R i).trans hf.symm)
  refine ⟨s.unop, ?_⟩
  intro L _ u v h hs
  let i := (finiteCoefficientAlgebra F R s.unop).val.toRingHom
  let g : Spec (.of (finiteCoefficientAlgebra F R s.unop)) ⟶ X := a
  have hg : Spec.map (CommRingCat.ofHom i) ≫ g = f := ha
  rw [← hg, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ g)
  exact (Projection.spec_map_comp_eq (restrict_eq u v s.unop h hs)).trans
    (Projection.spec_map_comp_eq (g := v) (f := i) rfl).symm

end
end SectionConjecture.LogBound.MarkedTransfer
