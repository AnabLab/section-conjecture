import SectionConjecture.Foundations.AbelJacobiSystem

/-!
# Pushforward on Jacobians

Item A4 of the Theorem 5.1 work list (#557), first part. Fix coherent systems of Abel–Jacobi maps
`𝒥Y` and `𝒥X` on curves `Y` and `X` (`AbelJacobiSystem`). A morphism `π : Y → X` induces
`π_* : J_Y → J_X`. Over a field `L/K` where `Y` has a point `y₀`, `π_*` is the homomorphism
through which `Y_L → X_L → (J_X)_L` factors by the Albanese property of `(J_Y)_L`. Here the second
map is the Abel–Jacobi map of `X` based at `π(y₀)`.

* `pushforwardAt 𝒥Y 𝒥X π L y₀ : (J_Y)_L ⟶ (J_X)_L`, with `abelJacobi_pushforwardAt`;
* `pushforwardAt_id` and `pushforwardAt_comp`: functoriality;
* `pushforwardAt_eq`: the pushforward does not depend on the base point.

The coherence of `𝒥Y` and `𝒥X` is what makes `pushforwardAt_eq` true. With Albanese maps chosen
independently at each point, as in `JacobianData`, it can fail.

Uses in the draft: the deck group of `C_n/X` acting on `J_n` (§5, splitglobal.tex l.11 and
l.50–59, and §3 `sec:metrored`), the norms `(π_{nb})_*` (§2, `thm:geonorm`), and the norm
compatibility of the classes `c_n` (§5, eq:metroclasses).
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {K : Type} [Field K] {X Y Z : SmoothProjCurve K}

/-- The base change `π_L : Y_L → X_L` of a morphism of curves. -/
abbrev baseChangeMap (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L] [Algebra K L] :
    Y.baseChange L ⟶ X.baseChange L :=
  (baseChangeOver K L).map π

namespace AbelJacobiSystem

variable (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem) (𝒥Z : Z.AbelJacobiSystem)

/-- **Pushforward on Jacobians at a point.** For `π : Y → X` and an `L`-point `y₀` of `Y`, the
homomorphism `(J_Y)_L → (J_X)_L` through which `Y_L → X_L → (J_X)_L` factors, where the second
map is the Abel–Jacobi map of `X` based at `π(y₀)`. By `pushforwardAt_eq` it does not depend on
`y₀`. -/
def pushforwardAt (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L] [Algebra K L]
    (y₀ : Y.Point L) : 𝒥Y.J.baseChange L ⟶ 𝒥X.J.baseChange L :=
  (𝒥Y.isAlbanese L y₀).lift
    (baseChangeMap π L ≫ 𝒥X.abelJacobi L (y₀ ≫ baseChangeMap π L))
    (by rw [← Category.assoc]; exact (𝒥X.isAlbanese L _).comp_eq_one)

/-- The defining property of `pushforwardAt`. -/
@[reassoc]
theorem abelJacobi_pushforwardAt (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L] [Algebra K L]
    (y₀ : Y.Point L) :
    𝒥Y.abelJacobi L y₀ ≫ Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X π L y₀) =
      baseChangeMap π L ≫ 𝒥X.abelJacobi L (y₀ ≫ baseChangeMap π L) :=
  (𝒥Y.isAlbanese L y₀).fac _ _

/-- The pushforward along the identity is the identity. -/
theorem pushforwardAt_id (L : Type) [Field L] [Algebra K L] (y₀ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥Y (𝟙 Y.toOver) L y₀ = 𝟙 _ := by
  apply (𝒥Y.isAlbanese L y₀).hom_ext
  rw [abelJacobi_pushforwardAt]
  have h : baseChangeMap (𝟙 Y.toOver) L = 𝟙 _ := (baseChangeOver K L).map_id Y.toOver
  rw [Hom.toOverHom_id, h, Category.comp_id, Category.id_comp]
  exact (Category.comp_id (𝒥Y.abelJacobi L y₀)).symm

/-- Pushforward is functorial. -/
theorem pushforwardAt_comp (π : Y.toOver ⟶ X.toOver) (ρ : X.toOver ⟶ Z.toOver) (L : Type)
    [Field L] [Algebra K L] (y₀ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥Z (π ≫ ρ) L y₀ =
      𝒥Y.pushforwardAt 𝒥X π L y₀ ≫ 𝒥X.pushforwardAt 𝒥Z ρ L (y₀ ≫ baseChangeMap π L) := by
  apply (𝒥Y.isAlbanese L y₀).hom_ext
  rw [abelJacobi_pushforwardAt, Hom.toOverHom_comp, abelJacobi_pushforwardAt_assoc,
    abelJacobi_pushforwardAt]
  simp only [Functor.map_comp, Category.assoc]

/-- **The pushforward does not depend on the base point.** The Abel–Jacobi maps of `Y` at `y₀`
and `y₁` differ by a translation (`abelJacobi_translate`), and `π_*` carries it to the
translation between the Abel–Jacobi maps of `X` at `π(y₀)` and `π(y₁)`. -/
theorem pushforwardAt_eq (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L] [Algebra K L]
    (y₀ y₁ : Y.Point L) : 𝒥Y.pushforwardAt 𝒥X π L y₀ = 𝒥Y.pushforwardAt 𝒥X π L y₁ := by
  apply (𝒥Y.isAlbanese L y₁).hom_ext
  rw [abelJacobi_pushforwardAt 𝒥Y 𝒥X π L y₁, 𝒥Y.abelJacobi_translate L y₀ y₁, GrpObj.div_comp,
    𝒥X.abelJacobi_translate L (y₀ ≫ baseChangeMap π L) (y₁ ≫ baseChangeMap π L),
    GrpObj.comp_div]
  simp only [Category.assoc, abelJacobi_pushforwardAt, comp_toUnit_assoc]

end AbelJacobiSystem

end SectionConjecture.SmoothProjCurve
