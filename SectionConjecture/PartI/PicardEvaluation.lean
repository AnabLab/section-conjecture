import SectionConjecture.PartI.AbelCart
import SectionConjecture.PartI.AbelFactor

/-!
# Evaluation of the Abel map on a geometric fibre

The normalized diagonal family evaluates to the class of a point minus the base point.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.PicBaseChange

variable {K : Type} [Field K] (X : SmoothProjCurve K) (E : Type) [Field E] [Algebra K E]

/-- Draft Lemma 9.3 (`lem:fibre`), over `E` and every extension of `E`: the
Picard-supported Abel map `ψ` of `X_E` based at `q` sends an `Ω`-point `t` of `X_E` to the class
of `t − q_Ω` on `X_Ω`. -/
theorem exists_picardAbel_sftBaseChange [IsIntegral X.toOver.left]
    (q : star E ⟶ X.sftBaseChange E) :
    ∃ (J₀ : AGp (Sp E)) (P : Lines (X.sftBaseChange E) (PicCore.over J₀.alg)),
      IsProjective J₀.alg.π ∧ GeometricallyConnected J₀.alg.π ∧
      ∃ (r : RepresentsZero (X.sftBaseChange E) q J₀ P)
        (ψ : PicCore.over (X.sftBaseChange E) ⟶ PicCore.over J₀.alg),
        ∀ {Ω : Type} [Field Ω] {i : Sp Ω ⟶ Sp E} {Y' : SchFT Ω}
          (c : SFT.Cart i Y' (X.sftBaseChange E))
          (reg : ∀ z, IsRegularLocalRing (Y'.X.Os z)) [IsIntegral Y'.X]
          [AlgebraicGeometry.IsNoetherian Y'.X] (t : Over.mk i ⟶ PicCore.over (X.sftBaseChange E))
          (q' : star Ω ⟶ Y'), q'.hom ≫ c.hom = i ≫ q.hom → ∀ a b : Y'.X.PrimeDiv,
          a.val = (cartLift c t).hom (⊥ : PrimeSpectrum Ω) →
          b.val = q'.hom (⊥ : PrimeSpectrum Ω) →
          r.onField c ((secOver J₀ (Over.mk i)).symm (t ≫ ψ)) =
            Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1) := by
  have := X.isProjective_sftBaseChange E q
  obtain ⟨J₀, P, hprop, hconn, r⟩ := Picard.exists_rep (X.sftBaseChange E) q
  obtain ⟨ψ, hψ⟩ := exists_onField_abel_cart q (X.rdim_sftBaseChange E) r
  exact ⟨J₀, P, hprop, hconn, r, ψ, hψ⟩

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- The `L`-point of `X_E` given by `y` and `ι`, as an `i`-point with `i = (SAV.specMap ι).left`. -/
noncomputable abbrev bcPoint {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L]
    [Algebra K L] (X : SmoothProjCurve K) (ι : E →ₐ[K] L) (y : SAV.spec K L ⟶ X.toOver) :
    Over.mk (SAV.specMap ι).left ⟶ PicCore.over (X.sftBaseChange E) :=
  Over.homMk (baseChangePoint ι y) (pullback.lift_snd _ _ _)

/-- At the base point, the induced point of the base change is obtained by composing with
`Spec L → Spec E`. -/
lemma bcPoint_base_left {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
    (X : SmoothProjCurve K) (ι : E →ₐ[K] L) (η : SAV.spec K E ⟶ X.toOver) :
    (bcPoint X ι (SAV.specMap ι ≫ η)).left = (SAV.specMap ι).left ≫ (X.sftPointOfSpec E η).hom := by
  change baseChangePoint ι (SAV.specMap ι ≫ η) = (SAV.specMap ι).left ≫
    pullback.lift (f := X.toOver.hom) (g := Spec.map (CommRingCat.ofHom (algebraMap K E)))
      η.left (𝟙 _) (by rw [Category.id_comp]; exact η.w)
  apply pullback.hom_ext <;>
    simp only [baseChangePoint, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      Over.comp_left, Category.comp_id]

end SectionConjecture
