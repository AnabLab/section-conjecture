import SectionConjecture.LogBound.Extension.Algebraic
import OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints

/-!
# Recovering a homomorphism from a projector

The projectors of Proposition 11.1 specify addition on points over
the completed algebraic closure. Check equality of morphisms on
geometric points to obtain a homomorphism over k and hence the induced
map of universal extensions.
-/

open SAV AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints

namespace SectionConjecture.LogBound.Vertical

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {G A : AbVar k} {n a : ℕ}

/-- Equality can be tested over any one extension of the algebraically
closed field k. -/
theorem ext_over [IsAlgClosed k] {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsReduced X.left] [IsSeparated Y.hom] (f g : X ⟶ Y)
    (h : ∀ p : spec k L ⟶ X, p ≫ f = p ≫ g) : f = g := by
  apply hom_ext_of_points
  intro p
  let q : spec k L ⟶ Over.mk (𝟙 (Spec (.of k))) :=
    Over.homMk (spec k L).hom (Category.comp_id _)
  apply Over.OverMorphism.ext
  apply (cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap k L)))).mp
  have e := h (q ≫ p)
  rw [Category.assoc, Category.assoc] at e
  exact congrArg (·.left) e

/-- A morphism of abelian varieties which is additive on L-points
is a homomorphism over k. -/
theorem mon_of_points [IsAlgClosed k] (f : G.sch ⟶ A.sch) (u : G.Point L →+ A.Point L)
    (hu : ∀ x, Additive.toMul (u x) = Additive.toMul x ≫ f) : IsMonHom f where
  one_hom := by
    let X : Over (Spec (.of k)) := Over.mk (𝟙 _)
    have : AlgebraicGeometry.IsReduced X.left := inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
    have : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
    apply ext_over (L := L) (X := X)
    intro p
    rw [← Category.assoc, one_eq_one, one_eq_one, comp_one, comp_one]
    exact (hu 0).symm.trans (congrArg Additive.toMul (map_zero u))
  mul_hom := by
    have : AlgebraicGeometry.IsIntegral G.sch.left :=
      GeometricallyIntegral.isIntegral_of_subsingleton G.sch.hom
    have : IsLocallyNoetherian G.sch.left := LocallyOfFiniteType.isLocallyNoetherian G.sch.hom
    have : AlgebraicGeometry.IsIntegral (G.sch ⊗ G.sch).left := by
      change AlgebraicGeometry.IsIntegral (Limits.pullback G.sch.hom G.sch.hom)
      infer_instance
    have : LocallyOfFiniteType (G.sch ⊗ G.sch).hom := by
      change LocallyOfFiniteType (Limits.pullback.fst G.sch.hom G.sch.hom ≫ G.sch.hom)
      infer_instance
    apply ext_over (L := L)
    intro p
    rw [mul_eq_mul, mul_eq_mul, comp_mul (f ⊗ₘ f), tensorHom_fst, tensorHom_snd,
      ← Category.assoc, comp_mul, comp_mul, ← Category.assoc, ← Category.assoc]
    let x := Additive.ofMul (p ≫ fst G.sch G.sch)
    let y := Additive.ofMul (p ≫ snd G.sch G.sch)
    have e := congrArg Additive.toMul (map_add u x y)
    exact ((hu (x + y)).symm.trans e).trans (congrArg₂ (· * ·) (hu x) (hu y))

/-- Express the same homomorphism in MixedTate without changing
the group objects. -/
theorem model_hom (f : G.sch ⟶ A.sch) [IsMonHom f] :
    ∃ g : model G ⟶ model A, g.asOver = f := by
  have hG : IsSFT G.sch.hom := AGp.isSFT_of_over_field G.sch
  have hA : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  have : @IsMonHom _ _ _ (model G).over (model A).over (model G).overGrp.toMonObj
      (model A).overGrp.toMonObj f := by
    change @IsMonHom _ _ _ G.sch A.sch (AGp.fromCommOver G.sch).overGrp.toMonObj
      (AGp.fromCommOver A.sch).overGrp.toMonObj f
    rw [AGp.overGrp_fromCommOver, AGp.overGrp_fromCommOver]
    infer_instance
  exact AGp.exists_asOver (G := model G) (H := model A) f

theorem model_action (V : Universal G n) (W : Universal A a)
    (g : model G ⟶ model A) (x : G.Point L) :
    Additive.toMul ((V.hom W g).base L x) = Additive.toMul x ≫ g.asOver := by
  apply Additive.ofMul.injective
  apply (points A L).injective
  change points A L ((points A L).symm (g.pt _ (points G L x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact (AGp.evalOver_asOver (s := base k L) g (Additive.toMul x)).symm

/-- The homomorphism of universal extensions induces precisely the
prescribed map on L-points. -/
theorem exists_hom [IsAlgClosed k] (V : Universal G n) (W : Universal A a)
    (f : G.sch ⟶ A.sch) (u : G.Point L →+ A.Point L)
    (hu : ∀ x, Additive.toMul (u x) = Additive.toMul x ≫ f) :
    ∃ g : model G ⟶ model A, g.asOver = f ∧ (V.hom W g).base L = u := by
  have := mon_of_points f u hu
  obtain ⟨g, hg⟩ := model_hom f
  refine ⟨g, hg, AddMonoidHom.ext fun x => Additive.toMul.injective ?_⟩
  rw [model_action, hg, hu]
  rfl

end
end SectionConjecture.LogBound.Vertical
