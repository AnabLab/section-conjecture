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
has no maps `C_n → C_b`, so the compatibility is stated for any such map. It holds because
`C_b^{loc} → X_k` is a base change of `[p^b]`, hence étale and proper, and `C_{n,k}` is connected,
so a map `C_{n,k} → C_b^{loc}` over `X_k` is determined by its value at one point
(`ext_of_formallyUnramified`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

variable {K : Type} [Field K]

/-- A point `Spec k → Y` over `K`, as a `k`-point of the base change `Y_k`. -/
def specPoint {k : Type} [Field k] [Algebra K k] {Y : Over (Spec (.of K))}
    (z : SAV.spec K k ⟶ Y) : 𝟙_ (Over (Spec (.of k))) ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (pullback.lift z.left (𝟙 _) (by simp)) (pullback.lift_snd _ _ _)

/-- `specPoint` is natural: the base change of `g : Y → Y'` sends the point `z` to `z ≫ g`. -/
@[reassoc]
theorem specPoint_comp {k : Type} [Field k] [Algebra K k] {Y Y' : Over (Spec (.of K))}
    (z : SAV.spec K k ⟶ Y) (g : Y ⟶ Y') :
    specPoint z ≫ (baseChangeOver K k).map g = specPoint (z ≫ g) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact ((Category.assoc _ _ _).trans
      (congrArg ((specPoint z).left ≫ ·) (pullback.lift_fst _ _ _))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (pullback.lift_fst _ _ _))).trans
        (pullback.lift_fst _ _ _).symm)
  · exact ((Category.assoc _ _ _).trans
      (congrArg ((specPoint z).left ≫ ·) (pullback.lift_snd _ _ _))).trans
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

/-! ### Maps into an unramified separated scheme -/

/-- The equalizer of two maps into a scheme that is formally unramified and locally of finite
type over the base is open: it is a pullback of the diagonal, an open immersion
(`FormallyUnramified.isOpenImmersion_diagonal`). -/
instance isOpenImmersion_equalizer_ι_left {S : Scheme} {X Y : Over S}
    [FormallyUnramified Y.hom] [LocallyOfFiniteType Y.hom] (f g : X ⟶ Y) :
    IsOpenImmersion (equalizer.ι f g).left := by
  refine MorphismProperty.of_isPullback
    ((Limits.isPullback_equalizer_prod f g).map (Over.forget _)).flip ?_
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
    (Over.prodLeftIsoPullback Y Y).hom]
  convert! (inferInstance : IsOpenImmersion (pullback.diagonal Y.hom))
  ext1 <;> simp [← Over.comp_left]

/-- **Maps into an unramified separated scheme agree if they agree at one point** (SGA 1,
Exp. I, Cor. 5.4). Let `f : Y → X` be formally unramified, locally of finite type and separated,
and let `g₁ g₂ : S → Y` agree over `X`, with `S` connected. If `x ≫ g₁ = x ≫ g₂` for some
`x : T → S` with `T` nonempty, then `g₁ = g₂`: their equalizer is open
(`isOpenImmersion_equalizer_ι_left`), closed (`isClosedImmersion_equalizer_ι_left`) and
nonempty. -/
theorem ext_of_formallyUnramified {X Y S T : Scheme} (f : Y ⟶ X) [FormallyUnramified f]
    [LocallyOfFiniteType f] [IsSeparated f] [ConnectedSpace S] [Nonempty T]
    {g₁ g₂ : S ⟶ Y} (h : g₁ ≫ f = g₂ ≫ f) (x : T ⟶ S) (hx : x ≫ g₁ = x ≫ g₂) : g₁ = g₂ := by
  let g₁' : Over.mk (g₁ ≫ f) ⟶ Over.mk f := Over.homMk g₁
  let g₂' : Over.mk (g₁ ≫ f) ⟶ Over.mk f := Over.homMk g₂ h.symm
  have : FormallyUnramified (Over.mk f).hom := ‹_›
  have : LocallyOfFiniteType (Over.mk f).hom := ‹_›
  have : IsSeparated (Over.mk f).hom := ‹_›
  have : ConnectedSpace (Over.mk (g₁ ≫ f)).left := inferInstanceAs (ConnectedSpace S)
  have hclopen : IsClopen (Set.range (equalizer.ι g₁' g₂').left) :=
    ⟨(equalizer.ι g₁' g₂').left.isClosedEmbedding.isClosed_range,
      (equalizer.ι g₁' g₂').left.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range (equalizer.ι g₁' g₂').left).Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty T›
    let x' : Over.mk (x ≫ g₁ ≫ f) ⟶ Over.mk (g₁ ≫ f) := Over.homMk x
    refine ⟨x t, (equalizer.lift x' (by ext1; exact hx)).left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]
    rfl
  have : Surjective (equalizer.ι g₁' g₂').left :=
    ⟨Set.range_eq_univ.mp (hclopen.eq_univ hne)⟩
  have : IsIso (equalizer.ι g₁' g₂').left :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, this⟩
  rw [← cancel_epi (equalizer.ι g₁' g₂').left]
  exact congr($(equalizer.condition g₁' g₂').left)

/-- The base change `X_k` of a curve is integral, since `X` is geometrically integral. -/
instance SmoothProjCurve.isIntegral_baseChange (X : SmoothProjCurve K) (k : Type) [Field k]
    [Algebra K k] : IsIntegral (X.baseChange k).left :=
  have : GeometricallyIntegral (X.baseChange k).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.toOver.hom _))
  GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChange k).hom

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
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hN : 0 < 1 * p ^ b := mul_pos one_pos (pow_pos (Fact.out : p.Prime).pos b)
  -- `C_b^{loc} → X_k` is a base change of `[p^b]`, which is étale and proper.
  have hmul : LocalCover.mulMap 𝒞.𝒥X k (1 * p ^ b) =
      (ofTC (LocalCover.jac 𝒞.𝒥X k)).times (1 * p ^ b) :=
    (Category.id_comp _).symm.trans
      (LocalCover.comp_mulMap (k := k) (𝒥 := 𝒞.𝒥X) (𝟙 _) (1 * p ^ b))
  have hsq : IsPullback (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ b)).left
      (LocalCover.toJac 𝒞.𝒥X (specPoint z) (1 * p ^ b)).left
      (LocalCover.abelEmbedding 𝒞.𝒥X (specPoint z)).left
      (LocalCover.mulMap 𝒞.𝒥X k (1 * p ^ b)).left :=
    (IsPullback.of_hasPullback (LocalCover.abelEmbedding 𝒞.𝒥X (specPoint z))
      (LocalCover.mulMap 𝒞.𝒥X k (1 * p ^ b))).map (Over.forget _)
  have hmulE : Etale (LocalCover.mulMap 𝒞.𝒥X k (1 * p ^ b)).left := by
    rw [hmul]
    exact (ofTC (LocalCover.jac 𝒞.𝒥X k)).times_etale hN
  have hmulP : IsProper (LocalCover.mulMap 𝒞.𝒥X k (1 * p ^ b)).left := by
    rw [hmul]
    exact (ofTC (LocalCover.jac 𝒞.𝒥X k)).times_proper _
  have : Etale (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ b)).left :=
    MorphismProperty.of_isPullback hsq.flip hmulE
  have : IsProper (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ b)).left :=
    MorphismProperty.of_isPullback hsq.flip hmulP
  have : Nonempty (𝟙_ (Over (Spec (.of k)))).left := ⟨IsLocalRing.closedPoint k⟩
  -- Both maps lie over `X_k`.
  have h₁ : en.hom ≫ LocalCover.levelMap 𝒞.𝒥X (specPoint z) 1 p hbn ≫
        LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ =
      (baseChangeOver K k).map g ≫ eb.hom ≫ LocalCover.toCurve 𝒞.𝒥X (specPoint z) _ := by
    rw [LocalCover.levelMap, LocalCover.map_toCurve, hen, heb, ← Functor.map_comp, hg]
  -- Both maps send `z'_n` to `o_b`.
  have h₂ : specPoint zn ≫ en.hom ≫ LocalCover.levelMap 𝒞.𝒥X (specPoint z) 1 p hbn =
      specPoint zn ≫ (baseChangeOver K k).map g ≫ eb.hom := by
    rw [reassoc_of% hen', LocalCover.basePoint_levelMap, specPoint_comp_assoc, hgz, heb']
  apply Over.OverMorphism.ext
  refine ext_of_formallyUnramified (LocalCover.toCurve 𝒞.𝒥X (specPoint z) (1 * p ^ b)).left ?_
    (specPoint zn).left ?_
  · simpa only [Over.comp_left, Category.assoc] using congrArg Over.Hom.left h₁
  · simpa only [Over.comp_left, Category.assoc] using congrArg Over.Hom.left h₂

end CoverTower

end SectionConjecture
