import SectionConjecture.Foundations.Jacobian

/-!
# Coherent systems of Abel–Jacobi maps

`JacobianData K X` gives an abelian variety `J/K` and, for every field `L/K` and point
`y₀ ∈ X(L)`, an Albanese map `X_L → J_L` based at `y₀`. Those maps are chosen independently: the
Albanese property fixes each one only up to an automorphism of `J_L`. So the data does not
determine pushforwards on Jacobians, the action of automorphisms of `X` on `J`, or their Galois
equivariance.

An `AbelJacobiSystem` is `JacobianData` whose Abel–Jacobi maps fit together as the maps
`z ↦ [z - y₀]` into `Pic⁰` do:

* `abelJacobi_translate`: over one field, changing the base point from `y₀` to `y₁` translates by
  `-[y₁ - y₀]`;
* `abelJacobi_baseChange`: along a `K`-algebra map `i : L → L'`, the map over `L'` at a point over
  `y` is the base change of the map over `L` at `y`. Maps are compared after composing with the
  projection `J_L → J`, which determines a morphism into `J_L` over `L`.

Uses: item A4 of the Theorem 5.1 work list (#557). The deck group of `C_n/X` acting on `J_n`
(draft §5, splitglobal.tex l.11 and l.50–59) and the norms `(π_{nb})_*` (§2, `thm:geonorm`) are
defined from an `AbelJacobiSystem`. Existence is `exists_abelJacobiSystem` in
`Standard/AbelJacobiSystem.lean`.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable {K : Type} [Field K]

/-- For a `K`-algebra map `i : L → L'`, the projection `Y_{L'} → Y_L` of schemes over `K`, the
base change of `Spec L' → Spec L`. -/
def baseChangeProj (Y : Over (Spec (.of K))) {L L' : Type} [Field L] [Algebra K L] [Field L']
    [Algebra K L'] (i : L →ₐ[K] L') :
    ((baseChangeOver K L').obj Y).left ⟶ ((baseChangeOver K L).obj Y).left :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom i.toRingHom)) (𝟙 _) (by simp) (by
    rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact (i.comp_algebraMap).symm)

/-- The projection `J_L → J` of schemes, for an abelian variety `J` over `K`. -/
abbrev baseChangeFst (J : AbelianVariety K) (L : Type) [Field L] [Algebra K L] :
    (J.baseChange L).toOver.left ⟶ J.toOver.left :=
  pullback.fst J.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- **A coherent system of Abel–Jacobi maps** for a curve `X`: `JacobianData` whose maps
`abelJacobi L y₀ : X_L → J_L` behave like `z ↦ [z - y₀]`. Changing the base point translates
(`abelJacobi_translate`), and the maps commute with base change along `K`-algebra maps of fields
(`abelJacobi_baseChange`). The Jacobian `Pic⁰_X` with these maps is one
(`exists_abelJacobiSystem`). -/
structure AbelJacobiSystem (X : SmoothProjCurve K) extends JacobianData K X where
  /-- Changing the base point from `y₀` to `y₁` translates by the class of `y₁` based at `y₀`:
  `[z - y₁] = [z - y₀] - [y₁ - y₀]`. -/
  abelJacobi_translate (L : Type) [Field L] [Algebra K L] (y₀ y₁ : X.Point L) :
    abelJacobi L y₁ = abelJacobi L y₀ / (toUnit _ ≫ y₁ ≫ abelJacobi L y₀)
  /-- Abel–Jacobi maps commute with base change: if `y' ∈ X(L')` lies over `y ∈ X(L)` along
  `i : L → L'`, the map at `y'` is the base change of the map at `y`, compared in `J`. -/
  abelJacobi_baseChange (L L' : Type) [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (i : L →ₐ[K] L') (y : X.Point L) (y' : X.Point L')
    (hy : y'.left ≫ baseChangeProj X.toOver i =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ y.left) :
    baseChangeProj X.toOver i ≫ (abelJacobi L y).left ≫ baseChangeFst J L =
      (abelJacobi L' y').left ≫ baseChangeFst J L'

end SectionConjecture.SmoothProjCurve
