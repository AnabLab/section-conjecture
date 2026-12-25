import SectionConjecture.AbelianVarieties.TorsionLift
import SectionConjecture.AbelianVarieties.GoodReductionGalois

/-!
# Affine coordinates for torsion on a good model

At each finite level of the connected–étale sequence in draft §4 (`splitlocal.tex`,
lines 15–23), one finite algebra describes the torsion points over every base algebra.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction
  (torsionScheme torsionInclusion)

/-- The affine correspondence over `Spec R`, packaged in the over category for the
finite levels in draft §4 (`splitlocal.tex`, lines 15–23). -/
private def algHomEquivSpecOver {R D S : Type} [CommRing R] [CommRing D] [CommRing S]
    [Algebra R D] [Algebra R S] :
    (D →ₐ[R] S) ≃ (specOver (algebraMap R S) ⟶ specOver (algebraMap R D)) :=
  Spec.homEquivAlgHom.symm.trans
    { toFun := fun f => Over.homMk f.val f.property
      invFun := fun f => ⟨f.left, Over.w f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- The points of `𝒜` killed by `m > 0` are represented by a finite `O`-algebra,
naturally in the test algebra. This applies in particular to `m = p ^ n` in draft §4
(`splitlocal.tex`, lines 15–23). -/
theorem exists_torsion_point_coordinates (m : ℕ) (hm : 0 < m) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra O D), Module.Finite O D ∧
      ∃ q : ∀ (S : Type) [CommRing S] [Algebra O S],
        (D →ₐ[O] S) ≃ {x : 𝒜.PointOf (algebraMap O S) // m • x = 0},
        ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra O S] [Algebra O S']
          (φ : D →ₐ[O] S) (ψ : S →ₐ[O] S'),
          𝒜.pointMap ψ.toRingHom ψ.comp_algebraMap (q S φ).1 = (q S' (ψ.comp φ)).1 := by
  let T := torsionScheme 𝒜.sch m
  have : IsFinite T.hom := (torsionScheme_finite_flat 𝒜.sch m hm).1
  have : IsAffine T.left := isAffine_of_isAffineHom T.hom
  let D := Γ(T.left, ⊤)
  let i := Spec.preimage (T.left.isoSpec.inv ≫ T.hom)
  let : Algebra O D := i.hom.toAlgebra
  have hi : Spec.map i = T.left.isoSpec.inv ≫ T.hom := Spec.map_preimage _
  have hfin : i.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hi]
    infer_instance
  let e : specOver (algebraMap O D) ≅ T := Over.isoMk T.left.isoSpec.symm hi.symm
  refine ⟨D, inferInstance, inferInstance, hfin, fun S _ _ =>
    algHomEquivSpecOver.trans (e.homToEquiv.trans
      (torsionPointEquiv 𝒜 (AddEquiv.refl _) m)), ?_⟩
  intro S S' _ _ _ _ φ ψ
  let j := torsionInclusion 𝒜.sch m
  change Additive.ofMul (specOverMap ψ.toRingHom ψ.comp_algebraMap ≫
      (specOverMap φ.toRingHom φ.comp_algebraMap ≫ e.hom) ≫ j) =
    Additive.ofMul ((specOverMap (ψ.comp φ).toRingHom (ψ.comp φ).comp_algebraMap ≫ e.hom) ≫ j)
  rw [← Category.assoc, ← Category.assoc]
  have h := specOverMap_comp φ.toRingHom ψ.toRingHom φ.comp_algebraMap ψ.comp_algebraMap
  exact congrArg (fun f => Additive.ofMul ((f ≫ e.hom) ≫ j)) h

end SectionConjecture.AV
