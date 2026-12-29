import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.AbelJacobiClosedImmersion
import SectionConjecture.Standard.ClosedImmersionSpecialFibre
import SectionConjecture.PartI.SpecialFibreAbel
import SectionConjecture.Standard.FiniteFieldOfDefinition

/-!
# The Abel map on good models, on the special fibre

Draft §2, `intnorms.tex` l.3–9: the Abel embedding `ι : X ↪ A` extends to a closed immersion
`𝒳 → 𝒜` of the good models over `O_k`. On the special fibre `𝒳 → 𝒜` is the Abel–Jacobi map
of the reduction `X₀` (`GoodModels.exists_specialFibre_abel`), which is a closed immersion
(`Standard.isClosedImmersion_abelJacobi`). A closed immersion on the special fibre is one
over `O_k` (`Standard.isClosedImmersion_of_specialFibre`), which gives
`GoodModels.isClosedImmersion_abel` in `JetSchemes.lean`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LocalCover

/-- The special fibre: base change along `Spec κ → Spec O`, for the residue field `κ` of `O`. -/
abbrev specialFibre {k : Type} [Field k] (O : ValuationSubring k) :
    Over (Spec (.of O)) ⥤ Over (Spec (.of (IsLocalRing.ResidueField O))) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O (IsLocalRing.ResidueField O))))

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k}
  (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

local notation "O_k" => placeSubring p (algebraMap k ℂ_[p])

local notation "κ" => IsLocalRing.ResidueField O_k

/-- **On the special fibre the Abel map of the good models is the Abel–Jacobi map of `X₀`**
(draft §2 l.3–9: "by the Néron property `𝒜 = Pic⁰(𝒳/O_k)`"). Let `𝒳 → 𝒜` be good models over
`O_k` extending the Abel embedding of `X` based at `z`. Then the special fibre `X₀` of `𝒳` is a
smooth projective geometrically integral curve over the residue field `κ`, and the special fibre
of `𝒳 → 𝒜` is, up to isomorphisms of source and target, the Abel–Jacobi map of a Jacobian of
`X₀` based at a point `z₀ ∈ X₀(κ)`, of the same dimension as the Jacobian of `X`.

Proof: `O_k` is a discrete valuation ring. `Pic⁰_{𝒳/O_k}` is an abelian scheme with generic fibre
`Pic⁰_X` and special fibre `Pic⁰_{X₀}` (S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*,
Springer 1990, §9.4, Proposition 4). An abelian scheme over a discrete valuation ring is the Néron
model of its generic fibre (*loc. cit.*, §1.2, Proposition 8), so `𝒜 ≅ Pic⁰_{𝒳/O_k}` extending
the identification of generic fibres. Let `z̃ ∈ 𝒳(O_k)` extend `z` (valuative criterion) and
`z₀` be its reduction. The map `x ↦ [x - z̃]` into `Pic⁰_{𝒳/O_k}` agrees with `𝒳 → 𝒜` on the
generic fibre, hence everywhere (*loc. cit.*, §1.2, Definition 1), and on the special fibre it
is `x ↦ [x - z₀]`, Albanese for `(X₀, z₀)` (J. S. Milne, *Jacobian varieties*, in *Arithmetic
Geometry*, Springer, 1986, Proposition 6.1). Both Jacobians have dimension the common genus of
`X` and `X₀`: the relative dimension of the abelian scheme `𝒜`. -/
theorem GoodModels.exists_specialFibre_abel (𝒢 : GoodModels 𝒥 z O_k) :
    ∃ (X₀ : SmoothProjCurve κ) (𝒥₀ : JacobianData κ X₀) (z₀ : X₀.Point κ)
      (e : (specialFibre O_k).obj 𝒢.curve.sch ≅ X₀.baseChange κ)
      (e' : (specialFibre O_k).obj 𝒢.jac.sch ≅ (𝒥₀.J.baseChange κ).toOver),
      𝒥₀.J.dim = 𝒥.J.dim ∧
        (specialFibre O_k).map 𝒢.abel = e.hom ≫ 𝒥₀.abelJacobi κ z₀ ≫ e'.inv := by
  have := isDiscreteValuationRing_placeSubring_algebraMap p k
  have := Standard.perfectField_residueField_placeSubring p (algebraMap k ℂ_[p])
  exact exists_closedFibre_abel 𝒥 z 𝒢

/-- The Abel map of good models of a curve of positive genus is a closed immersion
(draft §2 l.3–9): it is one on the special fibre. -/
theorem GoodModels.isClosedImmersion_abel_of_pos (hg : 0 < 𝒥.J.dim)
    (𝒢 : GoodModels 𝒥 z O_k) : IsClosedImmersion 𝒢.abel.left := by
  obtain ⟨X₀, 𝒥₀, z₀, e, e', hdim, h⟩ := GoodModels.exists_specialFibre_abel 𝒥 z 𝒢
  have := Standard.isClosedImmersion_abelJacobi 𝒥₀ (hdim ▸ hg) κ z₀
  apply Standard.isClosedImmersion_of_specialFibre
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsIso e'.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e'.inv))
  rw [h, Over.comp_left, Over.comp_left]
  infer_instance

end SectionConjecture.LocalCover
