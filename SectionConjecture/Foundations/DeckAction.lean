import SectionConjecture.Foundations.JacobianMaps
import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# The action of automorphisms of a curve on its Jacobian

Item A4b of the Theorem 5.1 work list (#557, #580). Fix a curve `Y` over `K` with a coherent system
of Abel–Jacobi maps `𝒥`, and a field `L/K` with a point `y₀ ∈ Y(L)`. An automorphism `τ` of
`Y_L` over `L` acts on `(J_Y)_L` by the pushforward `τ_*` (`pushforwardAt`), which does not depend
on `y₀` (`pushforwardAt_eq`).

* `autAction 𝒥 L y₀ : Aut (Y.baseChange L) →* End (𝒥.J.baseChange L)`, with `autAction_eq`
  (independence of `y₀`);
* `deckSubgroup π`: the automorphisms of `Y_L` over `X_L`, for `π : Y_L → X_L`;
* `groupRingAction 𝒥 L y₀ G : ℤ[G] →ₐ[ℤ] End (𝒥.J.baseChange L)` for a subgroup `G`, through
  which the idempotents of the deck group act.

In §5 (splitglobal.tex l.11 and l.50–59) the deck group `T_n = Δ/Δ_n` of `C_n/X` acts on `C_n`
only over `K̄`. This is why the action is defined over `L`. The projectors `E_n` and the factors
`F_n` (A5, #583) are built from `groupRingAction`.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type} [Field K] {X Y : SmoothProjCurve K}

/-- **The deck group** of `π : Y_L → X_L`: the automorphisms `τ` of `Y_L` over `L` with
`τ ≫ π = π`. -/
def deckSubgroup {L : Type} [Field L] [Algebra K L] (π : Y.baseChange L ⟶ X.baseChange L) :
    Subgroup (Aut (Y.baseChange L)) where
  carrier := {τ | τ.hom ≫ π = π}
  one_mem' := Category.id_comp π
  mul_mem' {τ σ} hτ hσ := by
    have h₁ : τ.hom ≫ π = π := hτ
    have h₂ : σ.hom ≫ π = π := hσ
    show (σ.hom ≫ τ.hom) ≫ π = π
    rw [Category.assoc, h₁, h₂]
  inv_mem' {τ} hτ := by
    have h : τ.hom ≫ π = π := hτ
    show τ.inv ≫ π = π
    exact (congrArg (τ.inv ≫ ·) h).symm.trans
      (Iso.inv_hom_id_assoc (τ : Y.baseChange L ≅ Y.baseChange L) π)

theorem mem_deckSubgroup {L : Type} [Field L] [Algebra K L] (π : Y.baseChange L ⟶ X.baseChange L)
    (τ : Aut (Y.baseChange L)) : τ ∈ deckSubgroup π ↔ τ.hom ≫ π = π :=
  Iff.rfl

namespace AbelJacobiSystem

variable (𝒥 : Y.AbelJacobiSystem) (L : Type) [Field L] [Algebra K L] (y₀ : Y.Point L)

/-- **The action of automorphisms of `Y_L` on `(J_Y)_L`**: `τ ↦ τ_*`. Multiplication in Mathlib's
`Aut` and in TauCeti's `End` are both composition in the order of `Function.comp`, so this is a
monoid homomorphism. It does not depend on `y₀` (`autAction_eq`). -/
def autAction : Aut (Y.baseChange L) →* AbelianVariety.End (𝒥.J.baseChange L) where
  toFun τ := End.ofHom (𝒥.pushforwardAt 𝒥 L τ.hom y₀)
  map_one' := by
    change End.ofHom (𝒥.pushforwardAt 𝒥 L (𝟙 _) y₀) = 1
    rw [pushforwardAt_id]
    rfl
  map_mul' τ σ := by
    change End.ofHom (𝒥.pushforwardAt 𝒥 L (σ.hom ≫ τ.hom) y₀) = _
    rw [pushforwardAt_comp, pushforwardAt_eq 𝒥 𝒥 L τ.hom (y₀ ≫ σ.hom) y₀, End.ofHom_comp]

theorem autAction_apply (τ : Aut (Y.baseChange L)) :
    End.toHom (𝒥.autAction L y₀ τ) = 𝒥.pushforwardAt 𝒥 L τ.hom y₀ :=
  rfl

/-- The action does not depend on the base point. -/
theorem autAction_eq (y₁ : Y.Point L) : 𝒥.autAction L y₀ = 𝒥.autAction L y₁ := by
  refine MonoidHom.ext fun τ ↦ ?_
  change End.ofHom (𝒥.pushforwardAt 𝒥 L τ.hom y₀) = End.ofHom (𝒥.pushforwardAt 𝒥 L τ.hom y₁)
  rw [pushforwardAt_eq 𝒥 𝒥 L τ.hom y₀ y₁]

/-- **The group ring of a group of automorphisms acting on `(J_Y)_L`**, the `ℤ`-linear extension
of `autAction`. For the deck group `G = deckSubgroup π`, elements `N·e` with `e` an idempotent of
`ℚ[G]` act through it. -/
def groupRingAction (G : Subgroup (Aut (Y.baseChange L))) :
    MonoidAlgebra ℤ G →ₐ[ℤ] AbelianVariety.End (𝒥.J.baseChange L) :=
  MonoidAlgebra.lift ℤ (AbelianVariety.End (𝒥.J.baseChange L)) G
    ((𝒥.autAction L y₀).comp G.subtype)

theorem groupRingAction_of (G : Subgroup (Aut (Y.baseChange L))) (τ : G) :
    𝒥.groupRingAction L y₀ G (MonoidAlgebra.of ℤ G τ) = 𝒥.autAction L y₀ τ :=
  MonoidAlgebra.lift_of _ _

end AbelJacobiSystem

end SectionConjecture.SmoothProjCurve
