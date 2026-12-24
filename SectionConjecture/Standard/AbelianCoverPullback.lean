import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.LocalCovers

/-!
# The covers `C_n` over `K̄` are pullbacks of `[p^n]` by the Abel map

Draft §5, splitglobal.tex l.9–12: "It chooses covers `C_n` with geometric deck group `J_X[p^n]`."
Over `K̄` the cover `C_n → X` of a splitting `f` (`coverField f p n`) is the maximal abelian
étale cover of `X_{K̄}` of exponent `p^n`, and that cover is the pullback of `[p^n] : J → J` by
the Abel map at any point `x₀ ∈ X(K̄)` (`LocalCover.cover`). This identification is used for the
tower `CoverTower` of Theorem 5.1 (`CoverTower.nonempty`).
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Standard result.** Let `f` be a splitting of the geometrically pro-`p` abelian quotient of
`π₁(X)`, multiplicative modulo `Δ_n = abelianLevel K F p n`, `X` a model of `F` with a coherent
Abel–Jacobi system `𝒥`, `C` a model of `coverField f p n` and `π : C → X` the map of models.
Then for every `x₀ ∈ X(K̄)` the base change `C_{K̄} → X_{K̄}` is isomorphic, over `X_{K̄}`, to the
pullback `X_{K̄} ×_{J,[p^n]} J` of multiplication by `p^n` by the Abel map at `x₀`
(draft §5, splitglobal.tex l.9–12).

Proof. The geometric group `Δ = ker pi1Res` is `π₁(X_{K̄})`, the Galois group of the maximal
extension of `F K̄` unramified at every place: inertia acts trivially on `K̄`. Since `f` is
multiplicative modulo `Δ_n` and splits `pi1Res`, `f(G_K)Δ_n ∩ Δ = Δ_n`
(`coverSubgroup_inf_ker`), so the function field of `C_{K̄}` is the fixed field of `Δ_n`, and
`C_{K̄} → X_{K̄}` is the connected finite étale Galois cover with group `Δ/Δ_n = Δ^{ab}/p^n`,
of degree `p^{2gn}`. The pullback of `[p^n]` by the Abel map is a connected finite étale Galois
cover of `X_{K̄}` with group `J[p^n] ≅ (ℤ/p^n)^{2g}`, abelian of exponent `p^n`, so it corresponds
to an open normal subgroup containing `Δ_n` of the same index, that is to `Δ_n`. Two connected
finite étale covers of `X_{K̄}` with the same subgroup are isomorphic over `X_{K̄}`
(A. Grothendieck, SGA 1, Exposé V, Proposition 8.2, for the Galois description of `π₁` of a
normal curve). The pullback statement is S. Lang, *Abelian varieties*, Interscience, 1959,
Chapter VI, Theorem 3, and J.-P. Serre, *Algebraic groups and class fields*, Springer, 1988,
Chapter VI, Proposition 9: every abelian étale cover of `X_{K̄}` of exponent dividing `p^n`
is a pullback of `[p^n]` by the Abel map, and the pullback is connected because the Abel map
induces `π₁(X_{K̄})^{ab} ≅ π₁(J_{K̄})`. For `g = 0` both covers are `X_{K̄}` itself. -/
theorem exists_iso_cover_of_coverField [CharZero K] (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (C : SmoothProjCurve K)
    (ηC : SAV.spec K (coverField f p n) ⟶ C.toOver) (hηC : Flat ηC.left ∧ Mono ηC.left)
    (π : C.toOver ⟶ X.toOver)
    (hπ : ηC ≫ π = SAV.specMap (IsScalarTower.toAlgHom K F (coverField f p n)) ≫ ηX)
    (x₀ : X.Point (AlgebraicClosure K)) :
    ∃ e : C.baseChange (AlgebraicClosure K) ≅ LocalCover.cover 𝒥 x₀ (p ^ n),
      e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
        (baseChangeOver K (AlgebraicClosure K)).map π := by
  sorry

end SectionConjecture.Standard
