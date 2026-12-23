import OAI.NumberTheory.ShaAV.Statement.Spec
import SectionConjecture.Standard.Jacobian
import SectionConjecture.Standard.PicardDescent
import SectionConjecture.Standard.PointedAlbanese

/-!
# A single Albanese variety over the ground field

Choose a closed point to obtain a finite extension and descend the Picard
scheme. The dual of its abelian part works over every extension, even when
the new field does not contain the original field of definition of the point.
-/

namespace SectionConjecture.JacobianExistence
open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- A smooth projective curve has a point over some finite extension of its ground field. -/
theorem exists_finite_point {K : Type} [Field K] (X : SmoothProjCurve K) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K'), Module.Finite K K' ∧
      Nonempty (SAV.spec K K' ⟶ X.toOver) := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨R, _, _, j, _, q, _⟩ :=
    SAV.exists_spec_patch (X := X.toOver) (Classical.arbitrary X.toOver.left)
  have : Algebra.FiniteType K R := SAV.finiteType_patch j
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨q⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (R ⧸ m) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  exact ⟨R ⧸ m, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K (R ⧸ m),
    ⟨SAV.specMap (Ideal.Quotient.mkₐ K m) ≫ j⟩⟩
/-- The dual of the abelian part of the descended Picard scheme has the pointed
Albanese universal property over each extension equipped with a curve point. -/
theorem exists_albaneseModel {K : Type} [Field K] (X : SmoothProjCurve K) :
    ∃ J₀ : AGp (Sp K), J₀.AbVar ∧ ∀ (L : Type) [Field L] [Algebra K L] {G : AGp (Sp L)}
      (_ : Cart (Sp.map (algebraMap K L)) G J₀) (x₀ : star L ⟶ X.sftBaseChange L),
      ∃ b : X.sftBaseChange L ⟶ G.alg, x₀ ≫ b = G.zeroHom ∧
        ∀ A : AGp (Sp L), A.AbVar → ∀ f : X.sftBaseChange L ⟶ A.alg, x₀ ≫ f = A.zeroHom →
          ∃! ψ : G ⟶ A, b ≫ ψ.alg = f := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨K', _, _, hfin, ⟨η⟩⟩ := exists_finite_point X
  have : IsFinite (Sp.map (algebraMap K K')) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  have : IsProjective (X.sftBaseChange K').π :=
    X.isProjective_sftBaseChange K' (X.sftPointOfSpec K' η)
  have : Smooth X.toSFT.π := X.smooth
  obtain ⟨E, _, _, hE⟩ := exists_picZero_form (Sp.map (algebraMap K K'))
    (X.toSFT.cart _) (X.sftPointOfSpec K' η)
  obtain ⟨C, i, hi⟩ := exists_abPart E
  obtain ⟨J₀, Q, q⟩ := DualTheory.exists_dual hi.ab
  refine ⟨J₀, q.right, fun L _ _ G g x₀ => ?_⟩
  have := X.isProjective_sftBaseChange L x₀
  let u := Sp.map (algebraMap K L)
  obtain ⟨P, r⟩ := hE u (X.toSFT.cart u) (E.cart u) x₀
  exact pointed_albanese r (hi.base (C.cart u) (E.cart u)) (q.base (C.cart u) g)

end SectionConjecture.JacobianExistence
