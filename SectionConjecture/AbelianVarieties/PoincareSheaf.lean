import SectionConjecture.AbelianVarieties.PoincareBundle
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Uniqueness of the parameter of a homogeneous Poincaré family

Two parameters that agree after sheafification define equal line bundle classes on an
fppf cover. On each member of this cover the unsheafified comparison gives equality of
the parameters. They agree globally since the fppf topology is subcanonical.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction

namespace SectionConjecture.AV.Bridge

/-- Two maps that agree on an fppf cover of the test scheme are equal. -/
private theorem eq_of_fppf_cover {S : Scheme.{0}} {T X : Over S} {d d' : T ⟶ X}
    {R : CategoryTheory.Sieve T} (hR : R ∈ (Scheme.fppfTopology.over S) T)
    (h : ∀ (U : Over S) (u : U ⟶ T), R u → u ≫ d = u ≫ d') : d = d' := by
  have hX : CategoryTheory.Presieve.IsSheaf (Scheme.fppfTopology.over S)
      (CategoryTheory.yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  apply (hX R hR).isSeparatedFor.ext
  intro U u hu
  change u ≫ d = u ≫ d'
  exact h U u hu

variable {k : Type} [Field k] {A D : AGp (Sp k)}

/-- Pulling back the Poincaré family is compatible with change of test scheme. -/
theorem pullbackClass_poincareBundle_comp (P : AGp.Bi A D) {T U : Over (Sp k)}
    (d : T ⟶ D.over) (u : U ⟶ T) :
    LineBundle.pullbackClass (u ⊗ₘ 𝟙 A.over).left
        (LineBundle.pullbackClass (d ⊗ₘ 𝟙 A.over).left
          (LineBundle.classOf (poincareBundle P))) =
      LineBundle.pullbackClass ((u ≫ d) ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) := by
  rw [← LineBundle.pullbackClass_comp]
  have H : (u ⊗ₘ 𝟙 A.over) ≫ (d ⊗ₘ 𝟙 A.over) = (u ≫ d) ⊗ₘ 𝟙 A.over := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp]
  exact congrArg
    (fun h => LineBundle.pullbackClass h (LineBundle.classOf (poincareBundle P)))
    (congrArg Over.Hom.left H)

/-- The pullback of the Poincaré bundle along `d`, as a homogeneous line-bundle class. -/
noncomputable def poincareClass {P : AGp.Bi A D}
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    {T : Over (Sp k)} (d : T ⟶ D.over) :
    (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T) :=
  ⟨LineBundle.pullbackClass (d ⊗ₘ 𝟙 A.over).left (LineBundle.classOf (poincareBundle P)),
    hP.pullback A.over d⟩

/-- The parameter map to the homogeneous presheaf is natural. -/
theorem map_poincareClass {P : AGp.Bi A D}
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    {T U : Over (Sp k)} (d : T ⟶ D.over) (u : U ⟶ T) :
    (UnbundledPicard.homogeneousPicardPresheaf A.over).map u.op (poincareClass hP d) =
      poincareClass hP (u ≫ d) := by
  apply Subtype.ext
  exact pullbackClass_poincareBundle_comp P d u

/-- The section of the homogeneous Picard sheaf given by the pullback along `d`. -/
noncomputable def poincareSheafClass {P : AGp.Bi A D}
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    {T : Over (Sp k)} (d : T ⟶ D.over) :
    (UnbundledPicard.homogeneousPicardSheaf A.over).obj.obj (.op T) :=
  (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
    (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) (poincareClass hP d)

/-- The sheafified class of the Poincaré family determines its parameter, for every test
scheme. -/
theorem poincareSheafClass_injective {P : AGp.Bi A D} (r : AGp.Bi.Rep P)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (T : Over (Sp k)) :
    Function.Injective fun d : T ⟶ D.over => poincareSheafClass hP d := by
  intro d d' e
  change poincareSheafClass hP d = poincareSheafClass hP d' at e
  have hR : (CategoryTheory.Presheaf.equalizerSieve
      (F := UnbundledPicard.homogeneousPicardPresheaf A.over) (X := .op T)
      (poincareClass hP d) (poincareClass hP d') : CategoryTheory.Sieve T) ∈
        (Scheme.fppfTopology.over (Sp k)) T :=
    CategoryTheory.Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over (Sp k))
      (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
        (UnbundledPicard.homogeneousPicardPresheaf A.over))
      (poincareClass hP d) (poincareClass hP d') e
  refine eq_of_fppf_cover hR fun U u hu => ?_
  have hu' : (UnbundledPicard.homogeneousPicardPresheaf A.over).map u.op
        (poincareClass hP d) =
      (UnbundledPicard.homogeneousPicardPresheaf A.over).map u.op
        (poincareClass hP d') := hu
  have hq : poincareClass hP (u ≫ d) = poincareClass hP (u ≫ d') :=
    (map_poincareClass hP d u).symm.trans (hu'.trans (map_poincareClass hP d' u))
  have hv : LineBundle.pullbackClass ((u ≫ d) ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) =
      LineBundle.pullbackClass ((u ≫ d') ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) := congrArg Subtype.val hq
  exact poincareBundle_lineClass_injective r U hv

end SectionConjecture.AV.Bridge
