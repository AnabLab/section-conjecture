import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.Standard.GaloisLocalization

/-!
# Open subgroups of the local group are fundamental groups of covers

Draft §5 (splitglobal.tex l.115–116, l.142–144 and l.340). Let `k` be a field over `K` with an
embedding `ι : K̄ → k̄` over `K`, and let `Π_v` be the pullback of the outer action of `G_K` on `Δ`
along the decomposition map `G_k → G_K` of `ι` (for `k = K_v` this is the group `Π_v` of
l.115–116). For a curve of genus at least two, `Π_v` is the geometrically pro-`p` fundamental
group of the base change `X_k`. So an open subgroup `U` of `Π_v` is the geometrically pro-`p`
fundamental group of the cover `C → X_k` that it defines, a curve over its field of constants `L`,
the fixed field of the image of `U` in `G_k`.

* `exists_curve_pi1_surjective_open` (`sorry`): the cover, given by its function field `E` over
  `L`, with a surjection `π₁(C) → U` compatible with the maps to the Galois groups, whose kernel
  on the geometric fundamental group `Δ_C` is the kernel of `Δ_C → Δ_C(p)`.
-/

namespace SectionConjecture

open TauCeti

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **An open subgroup of `Π_v` is the fundamental group of a cover** (draft §5, splitglobal.tex
l.115–116, "Put `Π_v` for the pullback of `Π` to `G_{K_v}`", l.142–144, "The geometric subgroup
fixing the distinguished origin is the pro-`p` group of `C_n`, by the same cofinality of normal
covers", and l.340, "The middle piece is `H¹(L_{j,w}, V_p J_n)`"). Let the curve `X` with function
field `F/K` have genus `g ≥ 2`, let `k` be a field over `K` with an embedding `ι : K̄ → k̄` over
`K`, and let `U` be an open subgroup of the local group `Π_v`, the pullback of the outer action
`ρ ∘ π` of `G_K` on `Δ = GeomProP K F p` along the decomposition map `G_k → G_K` of `ι`. Then
there are an intermediate field `L` of `k̄/k`, the function field `E` of a curve `C` over `L`, an
isomorphism `τ : L̄ ≅ k̄` over `L` from the algebraic closure `L̄ = Kbar L E` of `L` in `Ω_E`, and
a continuous surjection `Ψ : π₁(C) → U` such that
* `proj (Ψ γ) = τ ∘ γ|_{L̄} ∘ τ⁻¹` in `G_k` for `γ ∈ π₁(C)`;
* on the geometric fundamental group `Δ_C = ker (π₁(C) → G_L)`, the kernel of `Ψ` is the kernel
  of the map `Δ_C → Δ_C(p) = GeomProP L E p` to the maximal pro-`p` quotient.
So `L` is the fixed field of the image of `U` in `G_k`, and `Ψ` identifies the geometrically
pro-`p` fundamental group of `C` with `U` and `GeomProP L E p` with `Δ_U = Δ ∩ U`.

The centre of `Δ` is trivial (`center_geomProP_eq_bot`), so the extension `Π_v` of `G_k` by `Δ`
is the pullback of `Aut Δ → Out Δ` along its outer action. The outer action of `G_k` on
`π₁(X_{k̄})(p)`, transported along `ι_* : π₁(X_{k̄}) ≅ π₁(X_{K̄})`, is `ρ ∘ π` composed with the
decomposition map. Hence `Π_v` is the quotient of `π₁(X_k)` by the kernel of
`π₁(X_{k̄}) → Δ`. The open subgroup `U` pulls back to an open subgroup of `π₁(X_k)`, the
fundamental group of a connected finite étale cover `C → X_k`, geometrically connected over its
field of constants `L`. Its geometric fundamental group is the preimage of `Δ_U` in `π₁(X_{k̄})`,
whose maximal pro-`p` quotient is `Δ_U`, as over `K̄` in
`Standard.nonempty_maximalProPQuotient_equiv_of_range_eq_comap`. A. Grothendieck, *Revêtements
étales et groupe fondamental* (SGA 1), LNM 224, 1971, Exp. V, Prop. 8.2 (`π₁` of a normal curve
through its function field) and Exp. V, §5 (the Galois correspondence for finite étale covers),
Exp. IX, Thm. 6.1 (the homotopy exact sequence `1 → π₁(X_{k̄}) → π₁(X_k) → G_k → 1`), and Exp. X,
Cor. 1.8 (invariance of `π₁` of a proper curve under extension of algebraically closed base
fields).

Searched Mathlib, TauCeti, openai/math, pi1 and the other pinned dependencies for étale
fundamental groups of base changes of curves to fields that are not algebraic over `K`: none has
them. The project's comparisons of fundamental groups under extension of the constants
(`MarkedConstantExtension`, `PartI.exists_curve_geomProP_equiv`) need the new constants to be
algebraic over `K`. This needs further decomposition. -/
theorem exists_curve_pi1_surjective_open (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (U : Subgroup (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))
    (hU : IsOpen (U : Set (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))) :
    ∃ (L : IntermediateField k (AlgebraicClosure k)) (E : Type) (_ : Field E) (_ : Algebra L E),
      IsCurveFunctionField L E ∧
      ∃ (τ : Kbar L E ≃ₐ[L] AlgebraicClosure k) (Ψ : Pi1 L E →ₜ* U), Function.Surjective Ψ ∧
        (∀ γ x, τ (pi1Res L E γ x) = (OuterPullback.proj _ (Ψ γ :
          OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))) :
            AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) (τ x)) ∧
        ∀ δ : (pi1Res L E).ker, Ψ δ = 1 ↔ geomProPMk L E p δ = 1 := by
  sorry

end SectionConjecture
