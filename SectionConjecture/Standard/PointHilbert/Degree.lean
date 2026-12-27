import SectionConjecture.Standard.PointHilbert.Locus
import SectionConjecture.Standard.ReducedCurveH1
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global

/-!
# The degree of a finite scheme over a field is `h⁰` of its structure sheaf

`PointHilbert.finrank_eq_h`: for a finite flat morphism `p : Z → T`, the rank of `p` at `t`
(Mathlib's `Scheme.Hom.finrank`) is `h⁰(𝒪_{Z_t})` (openai/math's `ModSh.h` of the free
module of rank one).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.PointHilbert

/-- The case of a finite scheme over a field. -/
lemma finrank_eq_h_of_field {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Sp K) [IsFinite f]
    (t : Sp K) : f.finrank t = (RingSh.free X.𝒪 Unit).h f 0 := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : Flat f := inferInstance
  rw [Standard.ReducedCurveH1.h_free_unit, ← ModSh.finrank_sections]
  let β : CommRingCat.of K ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hβ : Spec.map β = X.isoSpec.inv ≫ f := by
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
    exact Scheme.isoSpec_inv_naturality f
  let : Algebra K Γ(X, ⊤) := β.hom.toAlgebra
  have : Module.Finite K Γ(X, ⊤) := by
    have : IsFinite (Spec.map β) := by rw [hβ]; infer_instance
    rw [IsFinite.SpecMap_iff] at this
    exact this
  have h1 : f.finrank t = Module.finrank K Γ(X, ⊤) := by
    have h2 := Scheme.Hom.finrank_SpecMap_algebraMap K Γ(X, ⊤) t
    rw [Module.rankAtStalk_eq_finrank_of_free] at h2
    refine Eq.trans ?_ h2
    change _ = (Spec.map β).finrank t
    rw [hβ, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [h1]
  let := Module.compHom X.𝒪.self.Sections f.spSections
  exact LinearEquiv.finrank_eq
    { X.sectionsEquiv with
      map_smul' := fun a x ↦ by
        change X.sectionsEquiv (β.hom a * x) = f.spSections a * X.sectionsEquiv x
        rw [map_mul, f.spSections_eq]
        rfl }

/-- The degree of the fibres of a finite flat morphism. -/
theorem finrank_eq_h {Z T : Scheme.{0}} (p : Z ⟶ T) [IsFinite p] [Flat p] (t : T) :
    p.finrank t = (RingSh.free (p.fiber t).𝒪 Unit).h (k := T.residueField t)
      (p.fiberToSpecResidueField t) 0 := by
  have sq : IsPullback (p.fiberι t) (p.fiberToSpecResidueField t) p (T.fromSpecResidueField t) :=
    IsPullback.of_hasPullback _ _
  have : IsFinite (p.fiberToSpecResidueField t) := MorphismProperty.of_isPullback sq ‹_›
  let x : Spec (T.residueField t) := IsLocalRing.closedPoint (T.residueField t)
  rw [← finrank_eq_h_of_field (K := T.residueField t) (p.fiberToSpecResidueField t) x]
  have h := Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x
  rw [h, T.fromSpecResidueField_apply]

end SectionConjecture.PointHilbert
