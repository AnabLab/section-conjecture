import SectionConjecture.PartI.CoordEndo
import SectionConjecture.PartI.GenericAbel
import SectionConjecture.Foundations.DeckAction

/-!
# Abel values under an automorphism of the curve

Draft §7, layerfinite.tex l.101–110: a deck transformation `τ` of a cover acts on the Abel
values of its points through the pushforward `τ_*` on the Jacobian, up to a constant. For a curve
`Y` over `E` with a coherent Abel–Jacobi system, a field `k` over `E`, a base point `q ∈ Y(k)` and
an automorphism `τ` of `Y_k`: if two points `y`, `y'` over a field `L ⊇ k` satisfy `y' = τ ∘ y`,
then `AJ_q(y') = τ_*(AJ_q(y)) + c` for a constant `c ∈ J(k)`
(`SmoothProjCurve.AbelJacobiSystem.exists_abelValue_aut`).
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve.AbelJacobiSystem

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry SAV

variable {E k L : Type} [Field E] [Field k] [Algebra E k] [Field L] [Algebra E L]
  {Y : SmoothProjCurve E} (𝒥 : Y.AbelJacobiSystem)

/-- **Abel values under an automorphism of the curve** (layerfinite.tex l.101–110, where the deck
transformations act on the Abel values through the Jacobian). Let `τ` be an automorphism of `Y_k`,
and `y`, `y'` two points of `Y` over a field `L`, made a field over `k` by `κ`, with `y' = τ ∘ y` as
points of `Y_k`. Then the Abel value of `y'` based at `q ∈ Y(k)` is `τ_*` of that of `y`, plus the
image of a point of `J(k)`; here `τ_* = autAction τ` acts on `J(L)` through `κ` (`endPointVia`).

Proof. `AJ_q ≫ τ_* = τ ≫ AJ_{τ(q)}` (`abelJacobi_pushforwardAt`, `autAction_apply`), and
`AJ_{τ(q)} = AJ_q - AJ_q(τ(q))` (`abelJacobi_translate`). Evaluating at `y` through `κ`:
`AJ_q(y') = AJ_q(τ(y)) = τ_*(AJ_q(y)) + AJ_q(τ(q))`, and `c = AJ_q(τ(q))` is defined over `k`. -/
theorem exists_abelValue_aut (q : Y.Point k) (τ : Aut (Y.baseChange k)) (κ : k →ₐ[E] L)
    (y y' : SAV.spec E L ⟶ Y.toOver)
    (h : baseChangePoint κ y' = baseChangePoint κ y ≫ τ.hom.left) :
    ∃ c : (ofTC 𝒥.J).Point k,
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k q) κ y' =
        AbelianVariety.endPointVia (𝒥.autAction k q τ) κ
          (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k q) κ y) + (ofTC 𝒥.J).map κ c := by
  sorry

end SectionConjecture.SmoothProjCurve.AbelJacobiSystem
