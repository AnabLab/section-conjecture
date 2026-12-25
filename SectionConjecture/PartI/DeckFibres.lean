import SectionConjecture.PartI.DeckGalois
import SectionConjecture.PartI.GenericAbel

/-!
# The deck group acts transitively on the geometric fibres of `C_n → X`

Draft §5, splitglobal.tex l.9–12, and layerfinite.tex l.41–44 ("the geometric covers are
pullbacks of multiplication by `p^n` by the Abel maps"). A `CoverTower` gives the cover
`π_n : C_n → X` and deck transformations `τ_n(t)` of `C_{n,K̄}` over `X_{K̄}`, one for each
`t ∈ T_n = J_X[p^n](K̄)`. Two points of `C_{n,K̄}` over a field `L ⊇ K̄` with the same image in
`X` differ by one of them (`CoverTower.exists_τ_of_comp_π_eq`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The deck group acts transitively on the geometric fibres of `C_n → X`** (splitglobal.tex
l.9–12). Let `L` be a field over `K̄` through `κ`, and `y₁`, `y₂` two `L`-points of `C_n` with the
same image in `X`. Then, as `L`-points of `C_{n,K̄}`, `y₂ = τ_n(t) ∘ y₁` for some `t ∈ T_n`.

Proof. `C_{n,K̄}` is the pullback of `[p^n]` by the Abel map `AJ_{x₀}` of `X`
(`Standard.exists_iso_cover_of_coverField`), with second projection a `p^n`-th root of
`AJ_{x₀} ∘ π_n` that differs from `φ_n` by a constant (`eq_toSpecOver_comp_of_pow_eq_one`, as in
`eq_τ_hom`). So `y₁` and `y₂` are pairs `(x, u₁)` and `(x, u₂)` with `p^n u₁ = p^n u₂ = AJ_{x₀}(x)`.
The difference `u₂ - u₁` is a `p^n`-torsion point of `J_X` over `L`, hence comes from some
`t ∈ J_X[p^n](K̄)` (`SAV.PowAPI.desc`). Since `τ_n(t)` is the translation `(x, u) ↦ (x, u + t)` on
the pullback (`τ_φ`, `τ_π`), `τ_n(t) ∘ y₁ = (x, u₂) = y₂` (`LocalCover.hom_ext`). -/
theorem exists_τ_of_comp_π_eq [CharZero K] (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ)
    {L : Type} [Field L] [Algebra K L] (κ : K̄ →ₐ[K] L)
    (y₁ y₂ : SAV.spec K L ⟶ (𝒞.C n).toOver) (h : y₁ ≫ 𝒞.π n = y₂ ≫ 𝒞.π n) :
    ∃ t : 𝒞.Deck n, baseChangePoint κ y₂ = baseChangePoint κ y₁ ≫ (𝒞.τ n t).hom.left := by
  sorry

end CoverTower

end SectionConjecture
