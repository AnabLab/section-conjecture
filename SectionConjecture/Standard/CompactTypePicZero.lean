import SectionConjecture.Foundations.CompactTypeCurve
import SectionConjecture.Standard.Jacobian

/-!
# `Pic⁰` of a curve of compact type

(ii) of the split of S1 (#1977): over an algebraically closed field, `Pic⁰` of a curve of compact
type is the product of the `Pic⁰` of its components. Restriction of line bundles to the
components gives homomorphisms `φ_v : Pic⁰(X) → Pic⁰(C_v)`, and there are homomorphisms
`ψ_v : Pic⁰(C_v) → Pic⁰(X)` with `φ_v ψ_v = 1`, `φ_w ψ_v = 0` for `w ≠ v` and `Σ_v ψ_v φ_v = 1`.
An automorphism of `X` that is the identity on a component `C_v` commutes with `φ_v` and `ψ_v`.

In the split of S1, `X` is the geometric special fibre of the stable model of `D_E`, the `φ_v`
and `ψ_v` of its components of positive genus are the homomorphisms `φ_i`, `ψ_i` of
`Standard.exists_goodModel_specialFibre_splitting`, and the automorphisms are the
specializations of automorphisms of `D_{ℂ_p}`.
-/

noncomputable section

namespace SectionConjecture.SchFT.CompactType

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

variable {κ : Type} [Field κ] {X : SchFT κ} (𝒞 : SchFT.CompactType X)

/-- The inclusion `C_v → X` of a component, as a morphism of schemes of finite type over `κ`. -/
def incl (v : 𝒞.V) : (𝒞.C v).toSFT ⟶ X :=
  ⟨𝒞.ι v, 𝒞.ι_over v⟩

/-- **Standard result.** ((ii) of the split of S1, #1977.) Let `X` be a curve of compact type over
an algebraically closed field `κ`, with components `C_v`, and let `D` represent `Pic⁰(X)`,
rigidified at a point `x` (`PicCore.RepresentsZero`), and `D_v` represent `Pic⁰(C_v)`, rigidified
at points `y_v`. Then there are homomorphisms `φ_v : D → D_v` and `ψ_v : D_v → D` such that:
* `φ_v` classifies the restriction of the universal family to `C_v` (normalized at `y_v`);
* `φ_v ψ_v = 1`, `φ_w ψ_v = 0` for `w ≠ v`, and `Σ_v ψ_v φ_v = 1`;
* if `α` is an automorphism of `X` with `α ∘ ι_v = ι_v`, and `a : D → D` classifies the pullback
  of the universal family along `α` (normalized at `x`), then `φ_v a = φ_v` and `a ψ_v = ψ_v`.

S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §9.2, Example 8;
Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §7.5. With
`π : X̃ = ⊔_v C_v → X` the normalization, there is an exact sequence
`(κ^×)^V → ⊕_{nodes} κ^× → Pic(X) → Pic(X̃) → 0`, where `π_* O_{X̃}^× / O_X^× = κ^×` at a node.
The first map is onto exactly when the dual graph is a tree. So restriction is an isomorphism
`Pic⁰(X) → ∏_v Pic⁰(C_v)`, functorially in the parameter scheme, and `ψ_v` is its inverse on
the `v`-th factor. An automorphism `α` maps components to
components, and `α(C_w) ≠ C_v` for `w ≠ v` when `α` is the identity on `C_v`. So `α^* ψ_v(L)`
restricts to `L` on `C_v` and to the trivial bundle on every other component, like `ψ_v(L)`.

Searched Mathlib, TauCeti and openai/math: openai/math represents `Pic⁰` of geometrically integral
projective curves only (`PicCore.Picard.exists_rep`). TauCeti has numerical Picard groups of
special fibres (`Curves/StableReduction/Picard`), not `Pic⁰` of reducible curves. -/
theorem exists_picZero_splitting [IsAlgClosed κ] {x : PicCore.star κ ⟶ X} {D : AGp (Sp κ)}
    {P : PicCore.Lines X (PicCore.over D.alg)} (r : PicCore.RepresentsZero X x D P)
    (y : ∀ v, PicCore.star κ ⟶ (𝒞.C v).toSFT) (Dv : 𝒞.V → AGp (Sp κ))
    (Pv : ∀ v, PicCore.Lines (𝒞.C v).toSFT (PicCore.over (Dv v).alg))
    (rv : ∀ v, PicCore.RepresentsZero (𝒞.C v).toSFT (y v) (Dv v) (Pv v)) :
    ∃ (φ : ∀ v, D ⟶ Dv v) (ψ : ∀ v, Dv v ⟶ D),
      (∀ v, PicCore.specializeLine _ (PicCore.toOver (φ v).alg) (Pv v) =
        PicCore.normalize (y v) (PicCore.restrictLine (𝒞.incl v) P)) ∧
      (∀ v, ψ v ≫ φ v = 𝟙 _) ∧ (∀ v w, v ≠ w → ψ v ≫ φ w = 0) ∧ ∑ v, φ v ≫ ψ v = 𝟙 D ∧
      ∀ (α : X ⟶ X) [IsIso α] (a : D ⟶ D) (v : 𝒞.V),
        PicCore.specializeLine _ (PicCore.toOver a.alg) P =
          PicCore.normalize x (PicCore.restrictLine α P) →
        𝒞.incl v ≫ α = 𝒞.incl v → a ≫ φ v = φ v ∧ ψ v ≫ a = ψ v := by
  sorry

end SectionConjecture.SchFT.CompactType
