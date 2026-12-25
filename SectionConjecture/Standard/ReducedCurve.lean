import SectionConjecture.Standard.Jacobian
import SectionConjecture.Standard.ReducedCurveH1
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-!
# Reduced curves and the normalizations of their components

`ReducedCurve.IsNormalization`: a family `ν_v : C_v → X` of finite morphisms from smooth projective
curves is the family of normalizations of the irreducible components of a reduced curve `X`.
N2a of the split of S1 (#1977), `ReducedCurve.sum_h1_le`, is `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`.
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

end SectionConjecture.ReducedCurve
