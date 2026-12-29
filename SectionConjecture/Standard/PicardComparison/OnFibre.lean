import SectionConjecture.Standard.PicardComparison.Abel
import SectionConjecture.Standard.PicardComparison.Fibres

/-!
# Identifying the Picard action on the two fibres

In step 5 of #2313 (Lemma 4.1), compare the usual pullback of the representing
group object with the Picard action in the generic and closed fibres.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.PicardComparison

open SmoothProjCurve.NormalModel (representsZero_pullback)
open JacobianExistence (abelFamily)
open AbelianVariety (IsAlbanese)
open AbelianVariety.Hom (toOverHom)

variable {S : Scheme.{0}} {k : Type} [Field k] {u : Sp k ⟶ S}
  {Z : SFT S} {s : SFT.base S ⟶ Z} {J : AGp S}
  {P : RelPic.Lines Z (RelPic.over J.alg)} (r : RelPic.RepresentsZero Z s J P)
  {Y : SchFT k} (c : SFT.Cart u Y Z) {x : star k ⟶ Y}
  (hx : x.hom ≫ c.hom = u ≫ s.hom)

/-- The family on the fibre with the actual pullback as parameter scheme. -/
abbrev fibreLine (J : AGp S) (P : RelPic.Lines Z (RelPic.over J.alg)) :
    Lines Y ((Over.pullback u).obj J.over) :=
  show Lines Y (PicCore.over (J.alg.baseChange u)) from
    RelPic.baseLine c (J.alg.cart u) P

include r hx in
/-- Identify the generic fibre of the Picard representative with the given Albanese
variety by matching the pointed map with the Abel family. -/
theorem exists_iso_fibre [Smooth J.alg.π] [IsProper J.alg.π] [GeometricallyConnected J.alg.π]
    [Smooth Y.π] [IsProper Y.π] [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    {B : AbelianVariety k} {j : PicCore.over Y ⟶ B.toOver}
    (hj : IsAlbanese (Over.homMk x.hom x.over : 𝟙_ (Over (Sp k)) ⟶ PicCore.over Y) j) :
    ∃ e : B.toOver ≅ (Over.pullback u).obj J.over, IsMonHom e.hom ∧
      specializeLine Y (j ≫ e.hom) (fibreLine c J P) = abelFamily Y x := by
  have : IsSFT ((Over.pullback u).obj J.over).hom :=
    inferInstanceAs (IsSFT (pullback.snd J.alg.π u))
  let D := AGp.fromCommOver ((Over.pullback u).obj J.over)
  have : Smooth D.alg.π := inferInstanceAs (Smooth (pullback.snd J.alg.π u))
  have : IsProper D.alg.π := inferInstanceAs (IsProper (pullback.snd J.alg.π u))
  have : GeometricallyConnected D.alg.π :=
    inferInstanceAs (GeometricallyConnected (pullback.snd J.alg.π u))
  have hD : D.AbVar := D.abVar_iff_of_field.mpr ⟨inferInstance,
    AGp.Good.geomIntegral ⟨inferInstance, inferInstance⟩⟩
  obtain ⟨e, he, h⟩ := exists_abel_iso hd hD (representsZero_pullback r c hx) hj
  rw [AGp.overGrp_fromCommOver] at he
  exact ⟨e, he, h⟩

include r hx in
/-- On an extension of the generic fibre the chosen identification intertwines the
Albanese action and the Picard action. -/
theorem action_fibre [Smooth Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    {B : AbelianVariety k} {j : PicCore.over Y ⟶ B.toOver}
    (hj : IsAlbanese (Over.homMk x.hom x.over : 𝟙_ (Over (Sp k)) ⟶ PicCore.over Y) j)
    (e : B.toOver ≅ (Over.pullback u).obj J.over) [hmon : IsMonHom e.hom]
    (he : specializeLine Y (j ≫ e.hom) (fibreLine c J P) = abelFamily Y x)
    (f : Y ≅ Y) (φ : B ⟶ B)
    (hφ : j ≫ toOverHom φ = (PicCore.toOver f.hom ≫ j) /
      (PicCore.toOver (Y.toBase ≫ x) ≫ PicCore.toOver f.hom ≫ j)) :
    specializeLine Y (e.inv ≫ toOverHom φ ≫ e.hom) (fibreLine c J P) =
      PicCore.normalize x (restrictLine f.inv (fibreLine c J P)) := by
  have : IsSFT ((Over.pullback u).obj J.over).hom :=
    inferInstanceAs (IsSFT (pullback.snd J.alg.π u))
  let D := AGp.fromCommOver ((Over.pullback u).obj J.over)
  have hm : @IsMonHom _ _ _ B.toOver D.over _ D.overGrp.toMonObj e.hom := by
    rw [show D.overGrp = _ from AGp.overGrp_fromCommOver _]
    exact hmon
  exact specialize_action hd (representsZero_pullback r c hx) hj e he f φ hφ

include r hx in
/-- On the closed fibre match the two representatives, allowing different
rigidification points. The same isomorphism intertwines every action. -/
theorem exists_iso_closed {D : AGp (Sp k)} {y : star k ⟶ Y}
    {Q : Lines Y (PicCore.over D.alg)} (r₀ : RepresentsZero Y y D Q) :
    ∃ e : (Over.pullback u).obj J.over ≅ D.over, IsMonHom e.hom ∧
      ∀ (α : Y ⟶ Y) (b : (Over.pullback u).obj J.over ⟶ (Over.pullback u).obj J.over)
        (a : D.over ⟶ D.over),
        specializeLine Y b (fibreLine c J P) =
          PicCore.normalize x (restrictLine α (fibreLine c J P)) →
        specializeLine Y a Q = PicCore.normalize y (restrictLine α Q) →
        b ≫ e.hom = e.hom ≫ a := by
  obtain ⟨e, he, h⟩ := exists_iso_action (representsZero_pullback r c hx) r₀
  rw [AGp.overGrp_fromCommOver] at he
  exact ⟨e, he, h⟩

end SectionConjecture.PicardComparison
