import SectionConjecture.PartI.PicardEvaluation
import SectionConjecture.PartI.DiagonalCentre

/-!
# Picard comparison on an iterated base change

For Lemma 9.3 (`lem:fibre`), the geometric model obtained by extending the constants in two
steps also lies in a Cartesian square over the intermediate function field of the Abel map.
The Cartesian lift used for Picard evaluation is the given rational point of the geometric model.
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.PicBaseChange

noncomputable section

private theorem spec_hom_tower {A B C : Type} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
    (spec B C).hom ≫ (spec A B).hom = (spec A C).hom := by
  change Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A B)) = Spec.map (CommRingCat.ofHom (algebraMap A C))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

variable {K k0 k : Type} [Field K] [Field k0] [Field k] [Algebra K k0] [Algebra K k]
  [Algebra k0 k] [IsScalarTower K k0 k]

/-- View a `k`-point of the base change to `k₀` as a `k`-point of the original curve. -/
def forgetCentre (X : SmoothProjCurve K) (z : spec k0 k ⟶ (X.baseChangeModel k0).toOver) :
    spec K k ⟶ X.toOver := by
  let π : (X.baseChangeModel k0).toOver.left ⟶ X.toOver.left :=
    pullback.fst X.toOver.hom (spec K k0).hom
  have hp : π ≫ X.toOver.hom = (X.baseChangeModel k0).toOver.hom ≫ (spec K k0).hom :=
    pullback.condition
  refine Over.homMk (z.left ≫ π) ?_
  rw [Category.assoc, hp, ← Category.assoc, z.w, spec_hom_tower]

/-- Forgetting the intermediate constants commutes with the action of an automorphism of
the geometric point's field. -/
theorem forgetCentre_specMap (X : SmoothProjCurve K) (σ : Gal(k/k0))
    (z : spec k0 k ⟶ (X.baseChangeModel k0).toOver) :
    X.forgetCentre (specMap σ.toAlgHom ≫ z) =
      specMap (σ.toAlgHom.restrictScalars K) ≫ X.forgetCentre z := by
  ext1
  let π : (X.baseChangeModel k0).toOver.left ⟶ X.toOver.left :=
    pullback.fst X.toOver.hom (spec K k0).hom
  let s := (specMap σ.toAlgHom).left
  change (s ≫ z.left) ≫ π = s ≫ z.left ≫ π
  exact Category.assoc _ _ _

variable {E : Type} [Field E] [Algebra K E] [Algebra E k] [IsScalarTower K E k]

set_option maxHeartbeats 400000 in
/-- The iterated geometric model is a base change of the curve over the function field
of the Abel map. Its rational points are the Cartesian lifts of their projections to that
curve (Lemma 9.3, `lem:fibre`). -/
theorem exists_towerCart (X : SmoothProjCurve K) :
    let X0 := X.baseChangeModel k0
    let Y := X0.baseChangeModel k
    ∃ c : SFT.Cart (spec E k).hom Y.toSFT (X.sftBaseChange E),
      ∀ z : spec k0 k ⟶ X0.toOver,
        (cartLift c (bcPoint X (IsScalarTower.toAlgHom K E k) (X.forgetCentre z))).hom =
          (X0.rationalPointOfSpec z).left := by
  let X0 := X.baseChangeModel k0
  let Y := X0.baseChangeModel k
  let i := (spec E k).hom
  let j := (spec K E).hom
  have hij : i ≫ j = (spec K k).hom := spec_hom_tower (A := K) (B := E) (C := k)
  let b₀ : SFT.Cart (spec k0 k).hom Y.toSFT X0.toSFT := X0.toSFT.cart (spec k0 k).hom
  let b₁ : SFT.Cart (spec K k0).hom X0.toSFT X.toSFT := X.toSFT.cart (spec K k0).hom
  let b : SFT.Cart (spec K k).hom Y.toSFT X.toSFT := (b₀.comp b₁).cast (spec_hom_tower (A := K) (B := k0) (C := k))
  let a : SFT.Cart j (X.sftBaseChange E) X.toSFT := X.toSFT.cart j
  have hw : b.hom ≫ X.toSFT.π = (Y.toSFT.π ≫ i) ≫ j := by
    rw [b.over, Category.assoc, hij]
  let f := a.pb.lift b.hom (Y.toSFT.π ≫ i) hw
  have hf₁ : f ≫ a.hom = b.hom := a.pb.lift_fst ..
  have hf₂ : f ≫ (X.sftBaseChange E).π = Y.toSFT.π ≫ i := a.pb.lift_snd ..
  have hb : IsPullback (f ≫ a.hom) Y.toSFT.π X.toSFT.π (i ≫ j) := by
    rw [hf₁, hij]
    exact b.pb
  let c : SFT.Cart i Y.toSFT (X.sftBaseChange E) := ⟨f, hb.of_right hf₂ a.pb⟩
  refine ⟨c, fun z ↦ ?_⟩
  let p := X0.rationalPointOfSpec z
  let t := bcPoint X (IsScalarTower.toAlgHom K E k) (X.forgetCentre z)
  let p' : Spec (.of k) ⟶ Y.toSFT.X := p.left
  let t' : Spec (.of k) ⟶ (X.sftBaseChange E).X := t.left
  have hp : p' ≫ Y.toSFT.π = 𝟙 (Spec (.of k)) := p.w
  have hp₀ : p' ≫ b₀.hom = z.left := pullback.lift_fst _ _ _
  have hpX : p' ≫ b.hom = (X.forgetCentre z).left :=
    (Category.assoc p' b₀.hom b₁.hom).symm.trans (congrArg (· ≫ b₁.hom) hp₀)
  have htX : t' ≫ a.hom = (X.forgetCentre z).left := pullback.lift_fst _ _ _
  have htE : t' ≫ (X.sftBaseChange E).π = i := t.w
  have hpc : p' ≫ c.hom = t' := by
    apply a.pb.hom_ext
    · change (p' ≫ f) ≫ a.hom = t' ≫ a.hom
      rw [Category.assoc, hf₁, hpX, htX]
    · change (p' ≫ f) ≫ (X.sftBaseChange E).π = t' ≫ (X.sftBaseChange E).π
      rw [Category.assoc, hf₂, ← Category.assoc, hp, Category.id_comp, htE]
  exact c.pb.hom_ext ((c.pb.lift_fst ..).trans hpc.symm)
    ((c.pb.lift_snd ..).trans hp.symm)

end

end SectionConjecture.SmoothProjCurve
