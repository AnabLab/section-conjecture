import SectionConjecture.Foundations.Jacobian
import SectionConjecture.Standard.ChowDescent

/-!
# Uniqueness of the Jacobian

`JacobianData K X` characterizes the Jacobian of `X` by the Albanese property of its
Abel–Jacobi maps over every field with a point, without a `K`-rational point. The abelian
variety is unique up to isomorphism, and depends on `X` only up to isomorphism. The choice of
`p` in §5 (`splitglobal.tex` l.24–28) asks for conditions on the Jacobian, and this shows that
they don't depend on the chosen Jacobian.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

open CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

/-- A geometrically integral curve acquires a point over its function field, whose spectrum
has integral self-product over the ground field. -/
private theorem exists_point_of_integral_self_product {K : Type} [Field K] (X : SmoothProjCurve K) :
    ∃ (L : Type) (field : Field L),
      letI : Field L := field
      ∃ (algebra : Algebra K L),
        letI : Algebra K L := algebra
        Nonempty (X.Point L) ∧ IsIntegral (pullback
          (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨R, i, hi, y, -⟩ :=
    Scheme.exists_Spec_apply_eq (Nonempty.some (inferInstance : Nonempty X.toOver.left))
  have : Nonempty (Spec R) := ⟨y⟩
  have : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion i)
  let : Algebra K R := (Spec.preimage (i ≫ X.toOver.hom)).hom.toAlgebra
  -- The function field of any nonempty affine chart supplies the point.
  let L := FractionRing R
  let sR : Spec R ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R))
  let sL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hsR : sR = i ≫ X.toOver.hom := Spec.map_preimage _
  let a : Spec (.of L) ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R L))
  have ha : a ≫ sR = sL := by
    dsimp only [a, sR, sL]
    rw [← Spec.map_comp]
    rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq K R L]
  refine ⟨L, inferInstance, inferInstance, ⟨⟨Over.homMk
    (pullback.lift (a ≫ i) (𝟙 _) (by rwa [Category.assoc, ← hsR, Category.id_comp]))
    (pullback.lift_snd _ _ _)⟩, ?_⟩⟩
  change IsIntegral (pullback sL sL)
  -- The affine chart remains integral after base change to the function field.
  have : IsIntegral (pullback X.toOver.hom sL) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  let first : R →ₐ[R] R ⊗[K] L := Algebra.TensorProduct.includeLeft
  have hFirst : Function.Injective first :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap K L).injective
  have : Nontrivial (R ⊗[K] L) := hFirst.nontrivial
  have : Nonempty (pullback sR sL : Scheme) :=
    Nonempty.map (fun x : Spec (.of (R ⊗[K] L)) ↦ (pullbackSpecIso K R L).inv x) inferInstance
  let e : pullback i (pullback.fst X.toOver.hom sL) ≅ pullback sR sL :=
    (pullbackRightPullbackFstIso X.toOver.hom sL i) ≪≫
      pullback.congrHom hsR.symm rfl
  have : Nonempty (pullback i (pullback.fst X.toOver.hom sL) : Scheme) :=
    Nonempty.map (fun x : (pullback sR sL : Scheme) ↦ e.inv x) inferInstance
  have : IsIntegral (pullback i (pullback.fst X.toOver.hom sL)) :=
    isIntegral_of_isOpenImmersion (pullback.snd i (pullback.fst X.toOver.hom sL))
  have : IsIntegral (pullback sR sL) := IsIntegral.of_isIso e.hom
  have : IsDomain (R ⊗[K] L) := (affine_isIntegral_iff _).mp
    (IsIntegral.of_isIso (pullbackSpecIso K R L).hom)
  -- Localize the base-changed coordinate ring at the nonzero elements of R.
  let scalarExtension : R ⊗[K] L →ₐ[R] L ⊗[K] L :=
    Algebra.TensorProduct.map (Algebra.ofId R L) (AlgHom.id K L)
  let : Algebra (R ⊗[K] L) (L ⊗[K] L) := scalarExtension.toAlgebra
  have : IsScalarTower R (R ⊗[K] L) (L ⊗[K] L) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (scalarExtension.commutes r).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[K] L) (nonZeroDivisors R))
      (L ⊗[K] L) :=
    IsLocalization.tensorProduct_tensorProduct K L _ L (by
      ext r
      simp [RingHom.algebraMap_toAlgebra, scalarExtension])
  have : IsDomain (L ⊗[K] L) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (M := Algebra.algebraMapSubmonoid (R ⊗[K] L) (nonZeroDivisors R))
      (map_le_nonZeroDivisors_of_injective (algebraMap R (R ⊗[K] L)) hFirst le_rfl)
  exact IsIntegral.of_isIso (pullbackSpecIso K L L).inv

/-- **Standard result.** The Jacobian of a smooth projective geometrically integral curve is
unique up to isomorphism over `K`: if `X ≅ X'` and `D`, `D'` are Jacobians of `X` and `X'`
in the sense of `JacobianData`, then `D.J ≅ D'.J`. Over the function field `L = K(X)` the
curve has its generic point, so both `D.J_L` and `D'.J_L` are Albanese varieties of the
pointed curve `X_L` and are isomorphic. Since `L/K` is regular, the isomorphism and its inverse
descend to `K` (Chow: `Hom_K(A, B) = Hom_L(A_L, B_L)` for a regular extension `L/K`).
J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer, 1986, §1 and §6;
B. Conrad, *Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*, Enseign. Math. 52
(2006), Theorem 3.19. -/
theorem nonempty_iso_jacobianData {K : Type} [Field K] {X X' : SmoothProjCurve K}
    (e : X.toOver ≅ X'.toOver) (D : JacobianData K X) (D' : JacobianData K X') :
    Nonempty (D.J ≅ D'.J) := by
  obtain ⟨L, hL, hKL, ⟨x⟩, hprod⟩ := exists_point_of_integral_self_product X
  let i : X.baseChange L ≅ X'.baseChange L := (baseChangeOver K L).mapIso e
  have ha := isAlbanese_iso_comp i (x₀' := x) rfl (D'.isAlbanese L (x ≫ i.hom))
  exact nonempty_iso_of_integral_baseChange L D.J D'.J ((D.isAlbanese L x).uniqueUpToIso ha)

end SectionConjecture.Standard
