import SectionConjecture.Foundations.AbelJacobiSystem

/-!
# Pushforward on Jacobians

Item A4 of the Theorem 5.1 work list (#557), first part. Fix coherent systems of Abel–Jacobi maps
`𝒥Y` and `𝒥X` on curves `Y` and `X` (`AbelJacobiSystem`), and a field `L/K` where `Y` has a point
`y₀`. A morphism `π : Y_L → X_L` over `L` induces `π_* : (J_Y)_L → (J_X)_L`. It is the
homomorphism through which `Y_L → X_L → (J_X)_L` factors by the Albanese property of `(J_Y)_L`,
where the second map is the Abel–Jacobi map of `X` based at `π(y₀)`. Morphisms over `L` are
allowed because the deck transformations of the covers `C_n` are defined only over `K̄`. A
morphism over `K` gives one over `L` by `baseChangeMap`.

* `pushforwardAt 𝒥Y 𝒥X L π y₀ : (J_Y)_L ⟶ (J_X)_L`, with `abelJacobi_pushforwardAt`;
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

/-- The base change `π_L : Y_L → X_L` of a morphism of curves over `K`. -/
abbrev baseChangeMap (π : Y.toOver ⟶ X.toOver) (L : Type) [Field L] [Algebra K L] :
    Y.baseChange L ⟶ X.baseChange L :=
  (baseChangeOver K L).map π

@[simp]
theorem baseChangeMap_id (L : Type) [Field L] [Algebra K L] :
    baseChangeMap (𝟙 Y.toOver) L = 𝟙 _ :=
  (baseChangeOver K L).map_id Y.toOver

@[simp]
theorem baseChangeMap_comp (π : Y.toOver ⟶ X.toOver) (ρ : X.toOver ⟶ Z.toOver) (L : Type)
    [Field L] [Algebra K L] : baseChangeMap (π ≫ ρ) L = baseChangeMap π L ≫ baseChangeMap ρ L :=
  (baseChangeOver K L).map_comp π ρ

namespace AbelJacobiSystem

variable (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem) (𝒥Z : Z.AbelJacobiSystem)

/-- **Pushforward on Jacobians at a point.** For a morphism `π : Y_L → X_L` over `L` and an
`L`-point `y₀` of `Y`, the homomorphism `(J_Y)_L → (J_X)_L` through which `Y_L → X_L → (J_X)_L`
factors, where the second map is the Abel–Jacobi map of `X` based at `π(y₀)`. By
`pushforwardAt_eq` it does not depend on `y₀`. -/
def pushforwardAt (L : Type) [Field L] [Algebra K L] (π : Y.baseChange L ⟶ X.baseChange L)
    (y₀ : Y.Point L) : 𝒥Y.J.baseChange L ⟶ 𝒥X.J.baseChange L :=
  (𝒥Y.isAlbanese L y₀).lift (π ≫ 𝒥X.abelJacobi L (y₀ ≫ π))
    (by rw [← Category.assoc]; exact (𝒥X.isAlbanese L _).comp_eq_one)

/-- The defining property of `pushforwardAt`. -/
@[reassoc]
theorem abelJacobi_pushforwardAt (L : Type) [Field L] [Algebra K L]
    (π : Y.baseChange L ⟶ X.baseChange L) (y₀ : Y.Point L) :
    𝒥Y.abelJacobi L y₀ ≫ Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀) =
      π ≫ 𝒥X.abelJacobi L (y₀ ≫ π) :=
  (𝒥Y.isAlbanese L y₀).fac _ _

/-- The pushforward along the identity is the identity. -/
theorem pushforwardAt_id (L : Type) [Field L] [Algebra K L] (y₀ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥Y L (𝟙 _) y₀ = 𝟙 _ := by
  apply (𝒥Y.isAlbanese L y₀).hom_ext
  rw [abelJacobi_pushforwardAt, Hom.toOverHom_id, Category.comp_id, Category.id_comp]
  exact (Category.comp_id (𝒥Y.abelJacobi L y₀)).symm

/-- Pushforward is functorial. -/
theorem pushforwardAt_comp (L : Type) [Field L] [Algebra K L]
    (π : Y.baseChange L ⟶ X.baseChange L) (ρ : X.baseChange L ⟶ Z.baseChange L)
    (y₀ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥Z L (π ≫ ρ) y₀ =
      𝒥Y.pushforwardAt 𝒥X L π y₀ ≫ 𝒥X.pushforwardAt 𝒥Z L ρ (y₀ ≫ π) := by
  apply (𝒥Y.isAlbanese L y₀).hom_ext
  rw [abelJacobi_pushforwardAt, Hom.toOverHom_comp, abelJacobi_pushforwardAt_assoc,
    abelJacobi_pushforwardAt]
  simp only [Category.assoc]

/-- **The pushforward does not depend on the base point.** The Abel–Jacobi maps of `Y` at `y₀`
and `y₁` differ by a translation (`abelJacobi_translate`), and `π_*` carries it to the
translation between the Abel–Jacobi maps of `X` at `π(y₀)` and `π(y₁)`. -/
theorem pushforwardAt_eq (L : Type) [Field L] [Algebra K L]
    (π : Y.baseChange L ⟶ X.baseChange L) (y₀ y₁ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥X L π y₀ = 𝒥Y.pushforwardAt 𝒥X L π y₁ := by
  apply (𝒥Y.isAlbanese L y₁).hom_ext
  rw [abelJacobi_pushforwardAt 𝒥Y 𝒥X L π y₁, 𝒥Y.abelJacobi_translate L y₀ y₁, GrpObj.div_comp,
    𝒥X.abelJacobi_translate L (y₀ ≫ π) (y₁ ≫ π), GrpObj.comp_div]
  simp only [Category.assoc, abelJacobi_pushforwardAt, comp_toUnit_assoc]

end AbelJacobiSystem

end SectionConjecture.SmoothProjCurve
