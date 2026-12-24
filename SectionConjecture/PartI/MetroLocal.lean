import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.LocalCovers

/-!
# The tower over a completion is the tower of local covers (#557, step L0)

Draft §5, `splitglobal.tex` l.15–20: "Assume at finite places outside a fixed finite set of
residue characteristics `S₀` that `s_p` is the pro-`p` abelian section of a local point. At each
such place `C_n` identifies with the pullback of `[p^n]` by the Abel map based at that point.
Indeed the splitting gives a rational lift above it. The unique pointed geometric isomorphism of
the covers thus descends. These descriptions are compatible over all levels."

For a field `k` over `K` (in the draft a completion `K_w`), a point `z : Spec k → X` and a lift
`z' : Spec k → C_n` of it, as the hypothesis `hloc` of `metrotower` provides, there is exactly one
isomorphism `C_{n,k} ≅ X_k ×_{J,[p^n]} J` over `X_k` that sends `z'` to `o_n = (z, 0)`
(`CoverTower.existsUnique_localCoverIso`). Here the right side is `LocalCover.level 𝒞.𝒥X z 1 p n`,
the local cover of §2 with `M = 1`. These isomorphisms are compatible with every map
`C_n → C_b` over `X` that matches the lifts (`CoverTower.localCoverIso_comp`). `CoverTower`
has no maps `C_n → C_b`, so the compatibility is stated for any such map.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

variable {K : Type} [Field K]

/-- A point `Spec k → Y` over `K`, as a `k`-point of the base change `Y_k`. -/
def specPoint {k : Type} [Field k] [Algebra K k] {Y : Over (Spec (.of K))}
    (z : SAV.spec K k ⟶ Y) : 𝟙_ (Over (Spec (.of k))) ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (pullback.lift z.left (𝟙 _) (by simp)) (pullback.lift_snd _ _ _)

namespace CoverTower

variable {F : Type} [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p) {k : Type} [Field k] [Algebra K k]

/-- **The global cover over `k` is the local cover** (draft §5 l.15–20). Let `z : Spec k → X`
have a lift `z' : Spec k → C_n`. Then there is exactly one isomorphism `C_{n,k} ≅ C_n^{loc}`
over `X_k` that sends `z'` to `o_n = (z, 0)`, where `C_n^{loc} = X_k ×_{J,[p^n]} J` is the local
cover of §2 at `z`.

Over `K̄`, `C_n → X` is the étale cover with group `Δ/Δ_n = J[p^n]` (`CoverTower.nonempty`), and
`φ_n` with `p^n φ_n = AJ_{x₀} ∘ π_n` and `φ_n ∘ τ_n(t) = φ_n + t` makes it a `J[p^n]`-torsor
over `X`. Since `AJ_z = AJ_{x₀} - AJ_{x₀}(z)`, the map `(π_n, φ_n - φ_n(z'))` is an isomorphism
of torsors onto the pullback of `[p^n]` by `AJ_z`, and it sends `z'` to `(z, 0)`. A pointed
isomorphism of connected étale covers is unique, so it commutes with `Gal(k̄/k)` because `z'` is
rational, and descends to `k`. -/
theorem existsUnique_localCoverIso [CharZero K] (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    {z : SAV.spec K k ⟶ 𝒞.X.toOver} {n : ℕ} {z' : SAV.spec K k ⟶ (𝒞.C n).toOver}
    (hz : z' ≫ 𝒞.π n = z) :
    ∃! e : (𝒞.C n).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n,
      e.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π n) ∧
        specPoint z' ≫ e.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _ := by
  sorry

/-- **The identifications are compatible over all levels** (draft §5 l.19–20). Take lifts
`z'_n`, `z'_b` of `z` and a map `g : C_n → C_b` over `X` with `g(z'_n) = z'_b`. Then the pointed
isomorphisms of `existsUnique_localCoverIso` turn `g` into `π_{nb} : (x, u) ↦ (x, [p^{n-b}] u)`.
Both maps `C_{n,k} → C_b^{loc}` lie over `X_k` and send `z'_n` to `o_b`. The target is étale over
`X_k` and `C_{n,k}` is connected, so they agree. -/
theorem localCoverIso_comp [CharZero K] {z : SAV.spec K k ⟶ 𝒞.X.toOver} {b n : ℕ} (hbn : b ≤ n)
    {zb : SAV.spec K k ⟶ (𝒞.C b).toOver} {zn : SAV.spec K k ⟶ (𝒞.C n).toOver}
    (g : (𝒞.C n).toOver ⟶ (𝒞.C b).toOver) (hg : g ≫ 𝒞.π b = 𝒞.π n) (hgz : zn ≫ g = zb)
    (eb : (𝒞.C b).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p b)
    (heb : eb.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π b))
    (heb' : specPoint zb ≫ eb.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _)
    (en : (𝒞.C n).baseChange k ≅ LocalCover.level 𝒞.𝒥X (specPoint z) 1 p n)
    (hen : en.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ = (baseChangeOver K k).map (𝒞.π n))
    (hen' : specPoint zn ≫ en.hom = LocalCover.basePoint 𝒞.𝒥X (specPoint z) _) :
    en.hom ≫ LocalCover.levelMap 𝒞.𝒥X (specPoint z) 1 p hbn =
      (baseChangeOver K k).map g ≫ eb.hom := by
  sorry

end CoverTower

end SectionConjecture
