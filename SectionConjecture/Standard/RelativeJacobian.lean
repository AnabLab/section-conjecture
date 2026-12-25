import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Standard.RelativePicZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese

/-!
# The Jacobian of a curve with good reduction, fibre by fibre

For the Abel map of good models on the special fibre (draft §2, `intnorms.tex` l.3–9, "by the
Néron property `𝒜 = Pic⁰(𝒳/O_k)`"). A smooth proper model `𝒳` of a curve over a discrete
valuation ring `O` has a relative Jacobian: an abelian scheme `𝒥𝒳` over `O` with a morphism
`a : 𝒳 → 𝒥𝒳` whose generic and special fibres are, up to translation, the Albanese maps of the
fibres of `𝒳` (`SmoothProjCurve.GoodModel.exists_relativeJacobian`).

The translation `f / (toUnit _ ≫ x₀ ≫ f)` of a morphism `f` to a group object is the map
`x ↦ f(x) − f(x₀)`, as in `SmoothProjCurve.AbelJacobiSystem.abelJacobi_translate`.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k}

/-- **Standard result.** Let `O` be a discrete valuation ring with fraction field `k` and
residue field `κ`, `X/k` a smooth projective geometrically integral curve with a rational point,
and `𝒳` a smooth proper model of `X` over `O` with geometrically connected fibres. Then there
are an abelian scheme `𝒥𝒳` over `O` (a smooth proper commutative group scheme with geometrically
connected fibres) and a morphism `a : 𝒳 → 𝒥𝒳` over `O` such that on the generic fibre and on the
special fibre, for every rational point `x₀` of the fibre, `x ↦ a(x) − a(x₀)` is an Albanese map
for the fibre based at `x₀`. The fibres of `𝒥𝒳` are given as abelian varieties `P/k` and
`P₀/κ` by isomorphisms of schemes over the fibres.

Namely `𝒥𝒳 = Pic⁰_{𝒳/O}` and `a(x) = [x − s]` for a section `s` of `𝒳`, which extends the
rational point by the valuative criterion. `Pic⁰_{𝒳/O}` is an abelian scheme
(S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.4, Proposition 4) that
commutes with base change, so its fibre over a point `t` of `Spec O` is the Jacobian of `𝒳_t`
(J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Cornell–Silverman eds., Springer,
1986, §8, Theorem 8.1, p. 192, and the discussion after it, p. 193, for projective flat
families of integral curves; `𝒳` is projective over `O`, being a regular proper curve over a
Dedekind scheme: Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford 2002, §8.3). The
map `x ↦ [x − x₀]` from a curve into its Jacobian is Albanese for `(C, x₀)` (Milne,
*loc. cit.*, Proposition 6.1, p. 185, for positive genus; in genus zero the Jacobian is a
point and every pointed map to an abelian variety is constant). On the fibre at `t`,
`a − a(x₀)` is `x ↦ [x − s_t] − [x₀ − s_t] = [x − x₀]`.

Searched Mathlib, TauCeti and openai/math. openai/math constructs Picard schemes and Abel maps
of curves over a field (`OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes`, under the
hypothesis class `PicCore.Picard`), not over a discrete valuation ring. In this repository,
`JacobianExistence.exists_good_picZero` (`Standard/RelativePicard.lean`) concerns the Picard
scheme of the generic fibre and gives no compatible map on the special fibre, and
`SmoothProjCurve.HasGoodReduction.jacobian` (`Standard/ConnectedEtale.lean`) gives a good
model of the Jacobian but says nothing about the special fibre or the Abel map. Both come from
`Pic⁰_{𝒳/O}`, but neither implies the other as stated: the present result needs a rational point
(without one there is no Abel map), and it does not ask the isomorphisms `i`, `i₀` to respect
the group laws, which the application (`LocalCover.exists_closedFibre_abel`) does not need.
Proof: from `exists_picZero_abelianScheme` and `existsUnique_comp_eq_of_abelFamily`. -/
theorem SmoothProjCurve.GoodModel.exists_relativeJacobian [IsDiscreteValuationRing O]
    {X : SmoothProjCurve k} (𝒳 : X.GoodModel O) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) :
    ∃ (𝒥𝒳 : Over (Spec (.of O))) (_ : GrpObj 𝒥𝒳) (_ : IsCommMonObj 𝒥𝒳) (_ : IsProper 𝒥𝒳.hom)
      (_ : Smooth 𝒥𝒳.hom) (_ : GeometricallyConnected 𝒥𝒳.hom) (a : 𝒳.sch ⟶ 𝒥𝒳)
      (P : AbelianVariety k) (i : (genericFibre O).obj 𝒥𝒳 ≅ P.toOver)
      (P₀ : AbelianVariety (IsLocalRing.ResidueField O))
      (i₀ : (Over.pullback (Spec.map (CommRingCat.ofHom
        (algebraMap O (IsLocalRing.ResidueField O))))).obj 𝒥𝒳 ≅ P₀.toOver),
      (∀ x₀ : 𝟙_ _ ⟶ (genericFibre O).obj 𝒳.sch,
        AbelianVariety.IsAlbanese x₀ (((genericFibre O).map a ≫ i.hom) /
          (toUnit _ ≫ x₀ ≫ (genericFibre O).map a ≫ i.hom))) ∧
      ∀ x₀ : 𝟙_ _ ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom
          (algebraMap O (IsLocalRing.ResidueField O))))).obj 𝒳.sch,
        AbelianVariety.IsAlbanese x₀
          (((Over.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap O (IsLocalRing.ResidueField O))))).map a ≫ i₀.hom) /
          (toUnit _ ≫ x₀ ≫ (Over.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap O (IsLocalRing.ResidueField O))))).map a ≫ i₀.hom)) := by
  let 𝒳S : SFT (Spec (.of O)) := { X := 𝒳.sch.left, π := 𝒳.sch.hom, sft := {} }
  have : Smooth 𝒳S.π := 𝒳.smooth
  have : IsProper 𝒳S.π := 𝒳.proper
  have : GeometricallyConnected 𝒳S.π := 𝒳.geometricallyConnected
  obtain ⟨l, hl⟩ := 𝒳.exists_section x
  obtain ⟨𝒥, a, hp, hs, hc, H⟩ :=
    JacobianExistence.exists_picZero_abelianScheme 𝒳S 𝒳.rdim_eq_one ⟨l, hl⟩
  obtain ⟨P, i, hP⟩ := JacobianExistence.exists_isAlbanese_fibre 𝒳S 𝒳.rdim_eq_one ⟨l, hl⟩ 𝒥 a
    (algebraMap O k) (H k (algebraMap O k))
  obtain ⟨P₀, i₀, hP₀⟩ := JacobianExistence.exists_isAlbanese_fibre 𝒳S 𝒳.rdim_eq_one ⟨l, hl⟩
    𝒥 a (algebraMap O (IsLocalRing.ResidueField O))
    (H _ (algebraMap O (IsLocalRing.ResidueField O)))
  exact ⟨𝒥.over, inferInstance, inferInstance, hp, hs, hc, Over.homMk a.hom a.over, P, i, P₀, i₀,
    hP, hP₀⟩

end SectionConjecture
