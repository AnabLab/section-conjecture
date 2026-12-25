import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Curves.Places
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Automorphisms of a curve of genus at least two are defined over a finite extension (N5b)

N5b of the split of S1 (#1977) by normal models. The automorphism clause of S1 concerns
automorphisms `τ_s` of `D_{ℂ_p}`. To extend them to a normal model over a discrete valuation
ring (N5a, `NormalModel.exists_extend_aut`), they must be defined over a finite extension of `E`
inside `ℂ_p`.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **Standard result.** (N5b of the split of S1, #1977.) Let `X` be a smooth projective curve of
genus at least `2` over a field `K` of characteristic `0`, with function field `F`, and `Ω ⊇ K`
an algebraically closed field. Every automorphism `τ` of `X_Ω` is the base change of an
automorphism `τ_L` of `X_L` for a finite extension `L` of `K` inside `Ω`: the projection
`X_Ω → X_L` intertwines `τ` and `τ_L`.

Proof in the literature. The automorphism group scheme of `X` is finite and unramified over `K`,
since `H⁰(X, T_X) = 0` for genus at least `2`: P. Deligne, D. Mumford, *The irreducibility of the
space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Theorem 1.11. In characteristic `0`
it is finite étale, so its `Ω`-points are its `K̄`-points, and each is defined over a finite
extension. Alternatively: `τ` is determined by its action on `J_Ω`, which is defined over `K̄`
since `End(J_{K̄}) = End(J_Ω)` (rigidity), and the image of the Abel–Jacobi map determines `τ`.

Searched Mathlib, TauCeti and openai/math: TauCeti has base change of endomorphisms of abelian
varieties (`AbelianVariety/End/BaseChange`); none has automorphism schemes of curves. -/
theorem exists_aut_descent {K : Type} [Field K] [CharZero K] (X : SmoothProjCurve K)
    {F : Type} [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hg : 2 ≤ TauCeti.genus K F) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (τ : Aut (X.baseChange Ω)) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (τL : Aut (X.baseChange L)),
      τ.hom.left ≫ baseChangeProj X.toOver L.val =
        baseChangeProj X.toOver L.val ≫ τL.hom.left := by
  sorry

end SectionConjecture.SmoothProjCurve
