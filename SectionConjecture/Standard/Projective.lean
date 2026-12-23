import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import Mathlib.AlgebraicGeometry.Group.Smooth
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.SpaceBaseChange
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Ample.ProjectivePresentation
import OAI.AlgebraicGeometry.FormalGeometry.Completion.GroundGeometricallyAmple
import OAI.AlgebraicGeometry.PELModuli.IntegralModel.GeometricAmpleNeighborhood

/-!
# Abelian varieties are projective

The proof assembles openai/math:
* `smooth_of_grpObj` (Mathlib): a geometrically reduced group scheme locally of finite type
  over a field is smooth;
* `exists_ground_geometrically_ample_symmetric_lineBundle`: a line bundle `L` on `A` whose
  pullback to the algebraic closure is ample (from an affine open neighbourhood of a point
  and the theorem of the cube, Mumford §6, Application 1);
* `proper_isAmple_of_field_baseChange`: ampleness descends along the field extension;
* `IsAmple.exists_projectivePresentation`: an ample line bundle on a proper scheme over an
  affine base gives a closed immersion into projective space.

The bridge `isProjective_of_projectivePresentation` translates HilbertConstruction's
projective presentations into `IsProjective` of `Transcendence.Geo.Proj`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective
open OAI.AlgebraicGeometry.FormalGeometry.Completion OAI.AlgebraicGeometry.PELModuli.IntegralModel

namespace SectionConjecture.Standard

theorem isIso_prod_lift_of_isTerminal {C : Type*} [Category C] {T X : C} (hT : IsTerminal T)
    [HasBinaryProduct T X] (f : X ⟶ T) : IsIso (prod.lift f (𝟙 X)) :=
  ⟨⟨prod.snd, by simp, by
    apply prod.hom_ext
    · exact hT.hom_ext _ _
    · simp⟩⟩

theorem isClosedImmersion_prod_lift_of_isTerminal {T X : Scheme.{0}} (hT : IsTerminal T)
    (f : X ⟶ T) : IsClosedImmersion (prod.lift f (𝟙 X)) := by
  have := isIso_prod_lift_of_isTerminal hT f
  infer_instance

theorem isProjective_affineProjectiveSpace_int (n : ℕ) :
    IsProjective (ProjectivePresentations.affineProjectiveSpace ℤ n).hom where
  embedding := by
    exact ⟨Fin (n + 1), inferInstance, 𝟙 _,
      isClosedImmersion_prod_lift_of_isTerminal specZIsTerminal _⟩

theorem isProjective_affineProjectiveSpace (k : Type) [CommRing k] (n : ℕ) :
    IsProjective (ProjectivePresentations.affineProjectiveSpace k n).hom := by
  have := isProjective_affineProjectiveSpace_int n
  let e := SpaceBaseChange.affineProjectiveSpaceBaseChangeIso (R := ℤ) (A := k) n
  have : IsIso e.hom.left := (inferInstance : IsIso ((Over.forget _).map e.hom))
  rw [← Over.w e.hom]
  have : IsProjective ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ k)))).obj
      (ProjectivePresentations.affineProjectiveSpace ℤ n)).hom := by
    change IsProjective (pullback.snd _ _)
    infer_instance
  exact IsProjective.comp_isClosedImmersion _ _

/-- A projective presentation over an affine base gives `IsProjective`. -/
theorem isProjective_of_projectivePresentation {X : Scheme.{0}} {R : CommRingCat.{0}}
    (f : X ⟶ Spec R) (P : ProjectivePresentations.ProjectivePresentation (Over.mk f)) :
    IsProjective f := by
  let e := SpaceBaseChange.projectiveSpaceOverSpecIso R P.dimension
  have hw := Over.w (P.embedding ≫ e.hom)
  simp only [Over.mk_hom] at hw
  rw [← hw]
  have := isProjective_affineProjectiveSpace R P.dimension
  have : IsClosedImmersion (P.embedding ≫ e.hom).left := by
    rw [Over.comp_left]
    have := P.closedImmersion
    have : IsIso e.hom.left := (inferInstance : IsIso ((Over.forget _).map e.hom))
    exact IsClosedImmersion.comp _ _
  exact IsProjective.comp_isClosedImmersion _ _

/-- An abelian variety is smooth over its base field. -/
theorem AbVar.smooth {k : Type} [Field k] (A : AbVar k) : Smooth A.sch.hom :=
  @smooth_of_grpObj k _ _ A.sch.hom inferInstance (inferInstanceAs (GrpObj A.sch))
    inferInstance

/-- An abelian variety over a field is projective: it admits a closed immersion into a
projective space `ℙ^σ` over the base field, with `σ` finite (openai/math's `IsProjective`).

Mumford, *Abelian Varieties*, §6, Application 1; Milne, *Abelian Varieties* (2008 notes),
Theorem 7.1. -/
theorem AbVar.isProjective {k : Type} [Field k] (A : AbVar k) : IsProjective A.sch.hom := by
  have := AbVar.smooth A
  obtain ⟨L, hL, -⟩ :=
    GroundGeometricallyAmple.Construction.exists_ground_geometrically_ample_symmetric_lineBundle
      k A.sch
  have hL' : L.IsAmple := GeometricAmpleNeighborhood.proper_isAmple_of_field_baseChange
    A.sch.hom L _ _ _ (IsPullback.of_hasPullback _ _) hL
  obtain ⟨P⟩ := hL'.exists_projectivePresentation A.sch.hom
  exact isProjective_of_projectivePresentation A.sch.hom P

end SectionConjecture.Standard
