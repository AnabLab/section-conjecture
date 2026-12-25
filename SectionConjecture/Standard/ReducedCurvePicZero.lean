import SectionConjecture.Standard.GenusConstancy
import SectionConjecture.Standard.Jacobian
import SectionConjecture.Standard.ReducedCurveH1
import SectionConjecture.Standard.ProperGlobalSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# `Pic⁰` of a reduced curve and the genera of its components (N2 of the split of S1)

Let `X` be a reduced connected proper curve over an algebraically closed field `κ`, and
`ν_v : C_v → X` the normalizations of its irreducible components. The split of S1 (#1977) by
normal models uses two standard facts:

* N2a `ReducedCurve.sum_h1_le`: `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`;
* N2b `ReducedCurve.exists_picZero_splitting`: if equality holds, pulling back along the `ν_v`
  identifies `Pic⁰(X)` with `∏_v Pic⁰(C_v)`, with sections `ψ_v`, compatibly with automorphisms
  of `X` that fix a component;
* N9 `ReducedCurve.euler_eq_one_sub_h1`: `χ(𝒪_X) = 1 − h¹(𝒪_X)`;
* N10 `SmoothProjCurve.euler_eq_one_sub_genus`: `χ(𝒪_C) = 1 − g` for a smooth projective curve
  `C` whose function field has genus `g`.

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

Proof in the literature. Let `ν : X̃ = ⊔ C_v → X`. In the sequence
`0 → 𝒪_X → ν_* 𝒪_{X̃} → Q → 0` the cokernel `Q` has finite support, so `H¹(X, Q) = 0` and
`H¹(X, 𝒪_X) → H¹(X, ν_* 𝒪_{X̃}) = ⊕_v H¹(C_v, 𝒪_{C_v})` is onto, as `ν` is finite. This is the
argument of The Stacks Project, Tag 0CE3. -/
theorem sum_h1_le [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X) (hν : IsNormalization ν) :
    ∑ v, h1 (C v).toSFT ≤ h1 X := by
  obtain ⟨U, hU, hoi, hdisj⟩ := hν.birational
  have := hν.finite
  simp only [h1, Standard.ReducedCurveH1.h_free_unit]
  exact Standard.ReducedCurveH1.sum_h1_le (fun v => (ν v).hom) X.π (fun v => (C v).toSFT.π)
    (fun v => (ν v).over) hd U hU hoi hdisj hν.surjective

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
a smooth connected affine group of dimension `h¹(𝒪_X) − Σ_v h¹(𝒪_{C_v}) = 0`: S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §9.2, Corollary 11 (and
Proposition 9, Example 8). So `(φ_v)_v : D → ∏ D_v` is an isomorphism, functorially in the
parameter scheme, and `ψ_v` is its inverse on the `v`-th factor. An automorphism `α` permutes the
components and induces isomorphisms `β_w : C_w → C_{α(w)}` with `α ν_w = ν_{α(w)} β_w`, so
`φ_w a = β_w^* φ_{α(w)}` as maps `D → D_w`. If `α ∘ ν_v = ν_v`, then `α(v) = v` and `β_v = 1`, so
`φ_v a = φ_v`; and for `w ≠ v` also `α(w) ≠ v`, so `φ_w a ψ_v = β_w^* φ_{α(w)} ψ_v = 0`. Hence
`a ψ_v = Σ_w ψ_w φ_w a ψ_v = ψ_v`.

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

/-- **Standard result.** (N9 of the split of S1, #1977.) Let `X` be a reduced connected proper
curve over an algebraically closed field `κ`. Then `χ(𝒪_X) = 1 − h¹(𝒪_X)`.

Proof in the literature. `hⁱ(𝒪_X) = 0` for `i ≥ 2` since `X` has dimension `1` (Grothendieck's
vanishing theorem: R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, III,
Theorem 2.7). `Γ(X, 𝒪_X)` is a finite `κ`-algebra (A. Grothendieck, J. Dieudonné, EGA III₁,
Théorème 3.2.1), reduced, and without nontrivial idempotents as `X` is connected; so it is a
finite field extension of `κ`, that is `κ`, and `h⁰(𝒪_X) = 1`.

In the split of S1 it turns the constancy of `χ` (`Standard.euler_specialFibre_eq`) into
`h¹(𝒪_{𝒳_s}) = g`, and, with N10, `h¹(𝒪_{C_v})` into the genus of `κ(v)`.

Proof: from `ModSh.euler_dim_one` and `Standard.h_free_zero_eq_one`. -/
theorem euler_eq_one_sub_h1 [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) :
    (RingSh.free X.X.𝒪 Unit).euler X.π = 1 - (h1 X : ℤ) := by
  have := X.π.noetherian_dom
  rw [ModSh.euler_dim_one _ _ (by rw [← Scheme.topologicalKrullDim_eq, hd]),
    Standard.h_free_zero_eq_one X.π, Nat.cast_one]

end SectionConjecture.ReducedCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

/-- **Standard result.** (N10 of the split of S1, #1977.) Let `C` be a smooth projective
geometrically integral curve over a field `K` with function field `F` (through the flat
monomorphism `η`). Then `χ(𝒪_C) = 1 − g(F)`.

Proof in the literature. `h⁰(𝒪_C) = 1` as `C` is geometrically integral and proper, and
`hⁱ(𝒪_C) = 0` for `i ≥ 2` (Grothendieck vanishing). By the Riemann–Roch theorem on `C`,
`ℓ(D) − h¹(𝒪_C(D)) = deg D + 1 − h¹(𝒪_C)` for divisors `D` on `C`, which are the divisors of `F/K`
as `C` is regular and proper (R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, IV,
Theorem 1.3, and II, §6). Since `h¹(𝒪_C(D)) = 0` for `deg D` large, `h¹(𝒪_C)` is the maximum of
`deg D + 1 − ℓ(D)`, which is the genus `TauCeti.genus K F` (H. Stichtenoth, *Algebraic Function
Fields and Codes*, Springer GTM 254, 2009, Definition 1.4.15 and Theorem 1.5.15). -/
theorem euler_eq_one_sub_genus {K : Type} [Field K] (C : SmoothProjCurve K) {F : Type} [Field F]
    [Algebra K F] (η : SAV.spec K F ⟶ C.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F) :
    (RingSh.free C.toSFT.X.𝒪 Unit).euler C.toSFT.π = 1 - (TauCeti.genus K F : ℤ) := by
  let f : C.toOver.left ⟶ Sp K := C.toOver.hom
  let M := C.toOver.left.𝒪.self
  change (C.toOver.left.𝒪.free Unit).euler f = _
  -- The free module of rank one is the structure sheaf.
  have free_eq : (C.toOver.left.𝒪.free Unit).euler f = M.euler f := by
    rw [(ModSh.freePi _ Unit).euler_eq f, ModSh.euler_pi f fun _ ↦ C.toOver.left.𝒪.vb_self.fp]
    simp [M]
  have h_one : M.h f 1 = TauCeti.genus K F := by
    rw [← genus_eq_tauCeti, ← JacobianGenus.finrank_cohomology_one_eq_genus hF C η hη]
    exact JacobianGenus.h_eq_finrank_cohomology _ K f 1
  have := f.noetherian_dom
  have dim_le : Order.krullDim C.toOver.left ≤ 1 :=
    ((Scheme.topologicalKrullDim_eq _).symm.trans C.dim_eq_one).le
  rw [free_eq, M.euler_dim_one f dim_le, h_one, C.h_zero_eq_one, Nat.cast_one]

end SectionConjecture.SmoothProjCurve
