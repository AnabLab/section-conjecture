import SectionConjecture.Standard.HomogeneousLineBundle

/-!
# Homogeneous families are algebraically trivial on geometric fibres

A family of line bundles on `A × T` whose transposed class on `T × A` is homogeneous stays
homogeneous after a change of the parameter scheme `T`. At a geometric point of `T` its fibre
is a homogeneous line bundle on an abelian variety over an algebraically closed field, so it is
algebraically trivial (`Standard.neutral_of_isHomogeneousPicardClass_of_isAlgClosed`). This is
the hypothesis of `nonempty_dualData_of_neutral`.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.AV.Bridge

variable {k : Type} [Field k]

/-- The swap `T × A ⟶ A × T` is natural in the parameter scheme `T`. -/
theorem tensorSwap_naturality (G : AGp (Sp k)) {T U : Over (Sp k)} (t : U ⟶ T) :
    (t ⊗ₘ 𝟙 G.over).left ≫ tensorSwap G T = tensorSwap G U ≫ PicCore.changeParam G.alg t := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, tensorSwap_fst, Category.assoc, PicCore.changeParam_fst, tensorSwap_fst]
    exact (Over.comp_left _ _ _ _ _).symm.trans (congrArg Over.Hom.left (by simp))
  · rw [Category.assoc, tensorSwap_snd, Category.assoc, PicCore.changeParam_snd,
      ← Category.assoc, tensorSwap_snd]
    exact (Over.comp_left _ _ _ _ _).symm.trans
      ((congrArg Over.Hom.left (by simp : (t ⊗ₘ 𝟙 G.over) ≫ fst T G.over = fst U G.over ≫ t)).trans
        (Over.comp_left _ _ _ _ _))

/-- Changing the parameter of a family on `A × T` commutes with moving its class to `T × A`. -/
theorem map_picClass_tensorSwap (G : AGp (Sp k)) {T U : Over (Sp k)} (t : U ⟶ T)
    (c : PicCore.Lines G.alg T) :
    (PicardSheaf.relativePicardPresheaf G.over).map t.op (picClass ((tensorSwap G T).picMap c)) =
      picClass ((tensorSwap G U).picMap (PicCore.specializeLine G.alg t c)) := by
  change LineBundle.pullbackClass (t ⊗ₘ 𝟙 G.over).left
    (picClass ((tensorSwap G T).picMap c)) = _
  rw [← picClass_picMap, Scheme.Hom.picMap_picMap, tensorSwap_naturality,
    ← Scheme.Hom.picMap_picMap]
  rfl

/-- A family on `A × T` whose transposed class on `T × A` is homogeneous is algebraically
trivial on every geometric fibre. This is the hypothesis of `nonempty_dualData_of_neutral`.
Its fibre at a geometric point `t` of `T` is homogeneous by base change
(`IsHomogeneousPicardClass.pullback`), hence algebraically trivial
(`Standard.neutral_of_isHomogeneousPicardClass_of_isAlgClosed`). -/
theorem neutral_of_isHomogeneousPicardClass {G : AGp (Sp k)} (hG : G.AbVar) {T : Over (Sp k)}
    (c : PicCore.Lines G.alg T)
    (hc : UnbundledPicard.IsHomogeneousPicardClass G.over T
      (picClass ((tensorSwap G T).picMap c))) :
    PicCore.Neutral G.alg c := by
  intro K _ _ i t
  have h := hc.pullback G.over t
  rw [map_picClass_tensorSwap] at h
  simpa using Standard.neutral_of_isHomogeneousPicardClass_of_isAlgClosed hG i _ h i (𝟙 _)

end SectionConjecture.AV.Bridge
