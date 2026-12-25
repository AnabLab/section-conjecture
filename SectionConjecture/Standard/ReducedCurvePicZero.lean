import SectionConjecture.Standard.Jacobian
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-!
# `Pic⁰` of a reduced curve and the genera of its components (N2 of the split of S1)

Let `X` be a reduced connected proper curve over an algebraically closed field `κ`, and
`ν_v : C_v → X` the normalizations of its irreducible components. The split of S1 (#1977) by
normal models uses two standard facts:

* N2a `ReducedCurve.sum_h1_le`: `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`;
* N2b `ReducedCurve.exists_picZero_splitting`: if equality holds, pulling back along the `ν_v`
  identifies `Pic⁰(X)` with `∏_v Pic⁰(C_v)`, with sections `ψ_v`, compatibly with automorphisms
  of `X` that fix a component.

`X` is the special fibre of a normal model of `D_E` whose components are the valuations `w_i`;
equality holds by the constancy of the Euler characteristic and `Σ g(κ(w_i)) = g`.

The normalizations are given by a family `ν_v` of finite morphisms from smooth projective curves
that cover `X` and are open immersions with disjoint images over a dense open `U ⊆ X`.
`h¹(𝒪)` is openai/math's `ModSh.h` of the free module `RingSh.free 𝒪 Unit` of rank one.
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}

/-- `ν_v : C_v → X` are **the normalizations of the irreducible components** of `X`: finite
morphisms from smooth projective curves that together cover `X`, and that over a dense open
`U ⊆ X` are open immersions with pairwise disjoint images. -/
structure IsNormalization (ν : ∀ v, (C v).toSFT ⟶ X) : Prop where
  finite : ∀ v, IsFinite (ν v).hom
  surjective : ∀ x : X.X, ∃ v y, (ν v).hom.base y = x
  birational : ∃ U : X.X.Opens, Dense (U : Set X.X) ∧
    (∀ v, IsOpenImmersion ((ν v).hom ∣_ U)) ∧
    ∀ v w y z, (ν v).hom.base y = (ν w).hom.base z → (ν v).hom.base y ∈ U → v = w

/-- `h¹(𝒪_Y)` for a scheme `Y` over `κ`. -/
abbrev h1 (Y : SchFT κ) : ℕ :=
  (RingSh.free Y.X.𝒪 Unit).h Y.π 1

/-- **Standard result.** (N2a of the split of S1, #1977.) Let `X` be a reduced connected proper
curve over an algebraically closed field `κ`, with normalizations `ν_v : C_v → X` of its
components. Then `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`.

Proof in the literature. Let `ν : X̃ = ⊔ C_v → X`. The sequence `0 → 𝒪_X → ν_* 𝒪_{X̃} → Q → 0`
with `Q` of finite length `δ` gives `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v}) + δ − #V + 1`, as `h⁰(𝒪_X) = 1`
(`X` reduced, connected, proper over `κ` algebraically closed). Since `X` is connected, the
components meet in at least `#V − 1` points, each contributing to `δ`: Q. Liu, *Algebraic
Geometry and Arithmetic Curves*, Oxford, 2002, §7.5, Proposition 5.4. -/
theorem sum_h1_le [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X) (hν : IsNormalization ν) :
    ∑ v, h1 (C v).toSFT ≤ h1 X := by
  sorry

/-- **Standard result.** (N2b of the split of S1, #1977.) Let `X` be a reduced connected proper
curve over an algebraically closed field `κ`, with normalizations `ν_v : C_v → X` of its
components, such that `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`. Let `D` represent `Pic⁰(X)`, rigidified at a
point `x`, and `D_v` represent `Pic⁰(C_v)`, rigidified at `y_v` (`PicCore.RepresentsZero`). Then
there are homomorphisms `φ_v : D → D_v` and `ψ_v : D_v → D` such that:
* `φ_v` classifies the pullback of the universal family along `ν_v` (normalized at `y_v`);
* `φ_v ψ_v = 1`, `φ_w ψ_v = 0` for `w ≠ v`, and `Σ_v ψ_v φ_v = 1`;
* if `α` is an automorphism of `X` with `α ∘ ν_v = ν_v`, and `a : D → D` classifies the pullback
  of the universal family along `α` (normalized at `x`), then `φ_v a = φ_v` and `a ψ_v = ψ_v`.

Proof in the literature. Pullback along `ν : ⊔ C_v → X` is onto `∏ Pic⁰(C_v)`, and its kernel is
a connected affine group of dimension `δ − #V + 1 = h¹(𝒪_X) − Σ_v h¹(𝒪_{C_v}) = 0`: S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §9.2, Proposition 9 and
Example 8; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §7.5, Lemma 5.18.
So `(φ_v)_v : D → ∏ D_v` is an isomorphism, functorially in the parameter scheme, and `ψ_v` is its
inverse on the `v`-th factor. An automorphism `α` permutes the components, and fixes the
component of `v` if `α ∘ ν_v = ν_v`; so `φ_w a ψ_v = φ_{α(w)} ψ_v = 0` for `w ≠ v`, and
`φ_v a ψ_v = 1`.

Searched Mathlib, TauCeti and openai/math: openai/math represents `Pic⁰` of geometrically
integral projective curves only (`PicCore.Picard.exists_rep`). TauCeti has numerical Picard groups
of special fibres (`Curves/StableReduction/Picard`), not `Pic⁰` of reducible curves.

This needs further decomposition. -/
theorem exists_picZero_splitting [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X]
    [ConnectedSpace X.X] (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X)
    (hν : IsNormalization ν) (hh : h1 X = ∑ v, h1 (C v).toSFT)
    {x : PicCore.star κ ⟶ X} {D : AGp (Sp κ)} {P : PicCore.Lines X (PicCore.over D.alg)}
    (r : PicCore.RepresentsZero X x D P) (y : ∀ v, PicCore.star κ ⟶ (C v).toSFT)
    (Dv : V → AGp (Sp κ)) (Pv : ∀ v, PicCore.Lines (C v).toSFT (PicCore.over (Dv v).alg))
    (rv : ∀ v, PicCore.RepresentsZero (C v).toSFT (y v) (Dv v) (Pv v)) :
    ∃ (φ : ∀ v, D ⟶ Dv v) (ψ : ∀ v, Dv v ⟶ D),
      (∀ v, PicCore.specializeLine _ (PicCore.toOver (φ v).alg) (Pv v) =
        PicCore.normalize (y v) (PicCore.restrictLine (ν v) P)) ∧
      (∀ v, ψ v ≫ φ v = 𝟙 _) ∧ (∀ v w, v ≠ w → ψ v ≫ φ w = 0) ∧ ∑ v, φ v ≫ ψ v = 𝟙 D ∧
      ∀ (α : X ⟶ X) [IsIso α] (a : D ⟶ D) (v : V),
        PicCore.specializeLine _ (PicCore.toOver a.alg) P =
          PicCore.normalize x (PicCore.restrictLine α P) →
        ν v ≫ α = ν v → a ≫ φ v = φ v ∧ ψ v ≫ a = ψ v := by
  sorry

end SectionConjecture.ReducedCurve
