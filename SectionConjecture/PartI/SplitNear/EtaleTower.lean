import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.SplitLocal
import SectionConjecture.Standard.SmoothProperFibres
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import OAI.AlgebraicGeometry.AbelianScheme.HomExtension

/-!
# The good étale tower `𝒴_n → 𝒴_b` (#1764)

Draft §4, `splitlocal.tex` l.22–33: the steps of `SplitLocal.exists_goodEtaleTower` in
`SplitNear/DiskLift.lean`, which imports this file.

* `GoodModels.divisionTorsor`: the division torsor `𝒞_N = 𝒳 ×_{𝒜,[N]} 𝒜` over `O`, with
  `GoodModels.torsorGenericIso`, the identification of its generic fibre with the local cover
  `C_N`, and the maps `GoodModels.torsorMap : 𝒞_N → 𝒞_{N'}` for `N = N' d`;
* `SplitLocal.exists_finiteEtaleCover` (l.23–28): the push-out of `𝒞_{p^n} → 𝒳` by the finite
  étale quotient of `𝒜[p^n]`, a finite étale cover `𝒴_n → 𝒳` with generic fibre `Y_n`;
* `GoodModels.goodModelOfEtale` (l.29–31): such a cover is a good model of its generic fibre, by
  `Standard.geometricallyConnected_of_smooth_of_isProper`;
* `GoodModels.exists_comp_eq_of_generic`: descent of morphisms along the finite flat surjection
  `𝒞_{p^n} → 𝒴_n`, by fpqc descent and the injectivity of base change to the generic fibre;
* `SplitLocal.exists_goodEtaleTower_of_comp_eq` (l.22–33): the tower, for any map `Y_n → Y_b`
  under `C_{p^n} → C_{p^b}`. The map `𝒴_n → 𝒴_b` comes from `𝒞_{p^n} → 𝒞_{p^b} → 𝒴_b` by descent
  along `𝒞_{p^n} → 𝒴_n`; it is a morphism of finite étale covers of `𝒳`, hence étale.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

namespace LocalCover.GoodModels

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} (𝒢 : GoodModels 𝒥 z O)

/-! ### Multiplication on `𝒜` and the division torsors -/

/-- **Multiplication by `N` on `𝒜`**: the `N`-th power of the identity of the group scheme `𝒜`
over `O`. -/
def mulMap (N : ℕ) : 𝒢.jac.sch ⟶ 𝒢.jac.sch :=
  (𝟙 𝒢.jac.sch) ^ N

/-- `[N d] = [N] ∘ [d]` on `𝒜`. -/
theorem mulMap_mul (N d : ℕ) : 𝒢.mulMap (N * d) = 𝒢.mulMap d ≫ 𝒢.mulMap N := by
  rw [mulMap, mulMap, mulMap, MonObj.comp_pow, Category.comp_id, ← pow_mul, mul_comm]

/-- The generic fibre of `𝒜` is the Jacobian `A = J_k`. -/
def jacGeneric : (genericFibre O).obj 𝒢.jac.sch ≅ (LocalCover.jac 𝒥 k).toOver :=
  𝒢.jac.generic ≪≫ (jacSelfIso 𝒥).symm

/-- The generic fibre of `𝒳` is `X_k`. -/
def curveGeneric : (genericFibre O).obj 𝒢.curve.sch ≅ X.baseChange k :=
  𝒢.curve.generic ≪≫ (curveSelfIso (X := X)).symm

/-- The generic fibre of the Abel map `𝒳 → 𝒜` is the Abel embedding `ι`. -/
theorem abel_jacGeneric :
    (genericFibre O).map 𝒢.abel ≫ 𝒢.jacGeneric.hom = 𝒢.curveGeneric.hom ≫ abelEmbedding 𝒥 z := by
  simp [jacGeneric, curveGeneric, reassoc_of% 𝒢.abel_generic]

/-- The generic fibre of multiplication by `N` on `𝒜` is multiplication by `N` on `A`. -/
theorem mulMap_jacGeneric (N : ℕ) :
    (genericFibre O).map (𝒢.mulMap N) ≫ 𝒢.jacGeneric.hom =
      𝒢.jacGeneric.hom ≫ LocalCover.mulMap 𝒥 k N := by
  have : IsMonHom 𝒢.jac.generic.hom := 𝒢.jac.isMonHom_generic
  have h1 : (genericFibre O).map (𝒢.mulMap N) = (𝟙 _) ^ N :=
    (((genericFibre O).homMonoidHom (X := 𝒢.jac.sch) (M := 𝒢.jac.sch)).map_pow (𝟙 _) N).trans
      (congrArg (· ^ N) ((genericFibre O).map_id _))
  have h2 : (𝒢.jacGeneric.hom ^ N) ≫ (jacSelfIso 𝒥).hom = 𝒢.jac.generic.hom ^ N := by
    rw [pow_comp_jacSelfIso, jacGeneric, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [comp_mulMap, ← cancel_mono (jacSelfIso 𝒥).hom, h2, h1, jacGeneric, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    MonObj.pow_comp, Category.id_comp]

/-- **The division torsor `𝒞_N = 𝒳 ×_{𝒜,[N]} 𝒜`** (splitlocal.tex l.23–24): the pullback of
multiplication by `N` on `𝒜` along the Abel map `𝒳 → 𝒜`. Its generic fibre is the local cover
`C_N` (`torsorGenericIso`). -/
abbrev divisionTorsor (N : ℕ) : Over (Spec (.of O)) :=
  pullback 𝒢.abel (𝒢.mulMap N)

/-- The projection `𝒞_N → 𝒳`. -/
def torsorToCurve (N : ℕ) : 𝒢.divisionTorsor N ⟶ 𝒢.curve.sch :=
  pullback.fst _ _

/-- The projection `𝒞_N → 𝒜`. -/
def torsorToJac (N : ℕ) : 𝒢.divisionTorsor N ⟶ 𝒢.jac.sch :=
  pullback.snd _ _

/-- The defining square of `𝒞_N`: the Abel map of `x` is `[N] u`. -/
theorem torsorToCurve_abel (N : ℕ) :
    𝒢.torsorToCurve N ≫ 𝒢.abel = 𝒢.torsorToJac N ≫ 𝒢.mulMap N :=
  pullback.condition

/-- **The map `𝒞_N → 𝒞_{N'}`**, `(x, u) ↦ (x, [d] u)`, for `N = N' * d`. -/
def torsorMap {N N' d : ℕ} (h : N = N' * d) : 𝒢.divisionTorsor N ⟶ 𝒢.divisionTorsor N' :=
  pullback.lift (𝒢.torsorToCurve N) (𝒢.torsorToJac N ≫ 𝒢.mulMap d) (by
    rw [torsorToCurve_abel, Category.assoc, ← mulMap_mul, h])

/-- `𝒞_N → 𝒞_{N'}` commutes with the projections to `𝒳`. -/
@[reassoc (attr := simp)]
theorem torsorMap_toCurve {N N' d : ℕ} (h : N = N' * d) :
    𝒢.torsorMap h ≫ 𝒢.torsorToCurve N' = 𝒢.torsorToCurve N :=
  pullback.lift_fst _ _ _

/-- `𝒞_N → 𝒞_{N'}` is `[d]` on the second coordinate. -/
@[reassoc (attr := simp)]
theorem torsorMap_toJac {N N' d : ℕ} (h : N = N' * d) :
    𝒢.torsorMap h ≫ 𝒢.torsorToJac N' = 𝒢.torsorToJac N ≫ 𝒢.mulMap d :=
  pullback.lift_snd _ _ _

/-- **The generic fibre of `𝒞_N` is `C_N`**: base change to `k` preserves fibre products, and the
generic fibres of the Abel map and of `[N]` are the Abel embedding and `[N]` on `A`. -/
def torsorGenericIso (N : ℕ) : (genericFibre O).obj (𝒢.divisionTorsor N) ≅ cover 𝒥 z N :=
  PreservesPullback.iso (genericFibre O) 𝒢.abel (𝒢.mulMap N) ≪≫
    @asIso _ _ _ _ (pullback.map _ _ _ _ 𝒢.curveGeneric.hom 𝒢.jacGeneric.hom 𝒢.jacGeneric.hom
      𝒢.abel_jacGeneric (𝒢.mulMap_jacGeneric N)) (pullback.map_isIso _ _ _ _ _ _ _ _ _)

/-- The identification of the generic fibre of `𝒞_N` with `C_N` respects the projections to the
curve. -/
@[reassoc (attr := simp)]
theorem torsorGenericIso_hom_toCurve (N : ℕ) :
    (𝒢.torsorGenericIso N).hom ≫ toCurve 𝒥 z N =
      (genericFibre O).map (𝒢.torsorToCurve N) ≫ 𝒢.curveGeneric.hom := by
  change ((PreservesPullback.iso (genericFibre O) 𝒢.abel (𝒢.mulMap N)).hom ≫
    pullback.map _ _ _ _ 𝒢.curveGeneric.hom 𝒢.jacGeneric.hom 𝒢.jacGeneric.hom
      𝒢.abel_jacGeneric (𝒢.mulMap_jacGeneric N)) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.map, pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc]
  rfl

/-- The identification of the generic fibre of `𝒞_N` with `C_N` respects the projections to the
Jacobian. -/
@[reassoc (attr := simp)]
theorem torsorGenericIso_hom_toJac (N : ℕ) :
    (𝒢.torsorGenericIso N).hom ≫ toJac 𝒥 z N =
      (genericFibre O).map (𝒢.torsorToJac N) ≫ 𝒢.jacGeneric.hom := by
  change ((PreservesPullback.iso (genericFibre O) 𝒢.abel (𝒢.mulMap N)).hom ≫
    pullback.map _ _ _ _ 𝒢.curveGeneric.hom 𝒢.jacGeneric.hom 𝒢.jacGeneric.hom
      𝒢.abel_jacGeneric (𝒢.mulMap_jacGeneric N)) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullback.map, pullback.lift_snd, PreservesPullback.iso_hom_snd_assoc]
  rfl

/-- The generic fibre of `𝒞_N → 𝒞_{N'}` is `C_N → C_{N'}`. -/
theorem torsorMap_generic {N N' d : ℕ} (h : N = N' * d) :
    (genericFibre O).map (𝒢.torsorMap h) ≫ (𝒢.torsorGenericIso N').hom =
      (𝒢.torsorGenericIso N).hom ≫ LocalCover.map 𝒥 z h := by
  apply LocalCover.hom_ext
  · rw [Category.assoc, Category.assoc, torsorGenericIso_hom_toCurve, LocalCover.map_toCurve,
      torsorGenericIso_hom_toCurve, ← Functor.map_comp_assoc, torsorMap_toCurve]
  · rw [Category.assoc, Category.assoc, torsorGenericIso_hom_toJac, LocalCover.map_toJac,
      torsorGenericIso_hom_toJac_assoc, ← Functor.map_comp_assoc, torsorMap_toJac,
      Functor.map_comp_assoc, mulMap_jacGeneric]

/-! ### Good models and descent -/

/-- A smooth projective curve is geometrically connected. -/
private theorem geometricallyConnected_toOver {K : Type} [Field K] (Y : SmoothProjCurve K) :
    GeometricallyConnected Y.toOver.hom := by
  refine ⟨fun k _ y Z p q h ↦ ?_⟩
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y p q h
  infer_instance

/-- **A finite étale cover of `𝒳` is a good model of its generic fibre** (splitlocal.tex
l.29–31): if `𝒴 → 𝒳` is finite étale with generic fibre the curve `Y`, then `𝒴` is smooth and
proper over `O`, and its fibres are geometrically connected since its generic fibre is
(`Standard.geometricallyConnected_of_smooth_of_isProper`). -/
def goodModelOfEtale {Y : SmoothProjCurve k} {𝒴 : Over (Spec (.of O))} (f : 𝒴 ⟶ 𝒢.curve.sch)
    [IsFinite f.left] [Etale f.left] (e : (genericFibre O).obj 𝒴 ≅ Y.toOver) :
    Y.GoodModel O where
  sch := 𝒴
  proper := by
    rw [← Over.w f]
    infer_instance
  smooth := by
    rw [← Over.w f]
    infer_instance
  geometricallyConnected := by
    have : IsProper 𝒴.hom := by
      rw [← Over.w f]
      infer_instance
    have : Smooth 𝒴.hom := by
      rw [← Over.w f]
      infer_instance
    let s := Spec.map (CommRingCat.ofHom (algebraMap O k))
    have : GeometricallyConnected (pullback.snd 𝒴.hom s) := by
      have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
      have : GeometricallyConnected Y.toOver.hom := geometricallyConnected_toOver Y
      have he : pullback.snd 𝒴.hom s = e.hom.left ≫ Y.toOver.hom := (Over.w e.hom).symm
      have : MorphismProperty.RespectsIso @GeometricallyConnected :=
        MorphismProperty.IsStableUnderBaseChange.respectsIso
      rw [he]
      exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected) _ _).mpr
        inferInstance
    exact Standard.geometricallyConnected_of_smooth_of_isProper 𝒴.hom s
  generic := e

/-- **Descent along a flat surjection, from the generic fibre.** Let `q : 𝒞 → 𝒴` be a
quasi-compact flat surjection of schemes over `O`, with `𝒞` flat over `O`, and let `𝒴'` be
separated over `O`. A morphism `g : 𝒞 → 𝒴'` whose generic fibre factors through that of `q`
factors through `q`: its two composites with the projections `𝒞 ×_𝒴 𝒞 ⇉ 𝒞` agree on the generic
fibre, hence agree, since `𝒞 ×_𝒴 𝒞` is flat over `O`
(`OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective`), and `q` is an
effective epimorphism (fpqc descent). -/
theorem exists_comp_eq_of_generic {𝒞 𝒴 𝒴' : Over (Spec (.of O))} (q : 𝒞 ⟶ 𝒴)
    [QuasiCompact q.left] [Flat q.left] [Surjective q.left] [Flat 𝒞.hom] [IsSeparated 𝒴'.hom]
    (g : 𝒞 ⟶ 𝒴') (T : (genericFibre O).obj 𝒴 ⟶ (genericFibre O).obj 𝒴')
    (hT : (genericFibre O).map q ≫ T = (genericFibre O).map g) :
    ∃ τ : 𝒴 ⟶ 𝒴', q ≫ τ = g := by
  let A : Over (Spec (.of O)) := Over.mk (pullback.fst q.left q.left ≫ 𝒞.hom)
  let b₁ : A ⟶ 𝒞 := Over.homMk (pullback.fst q.left q.left)
  let b₂ : A ⟶ 𝒞 := Over.homMk (pullback.snd q.left q.left) (by
    change pullback.snd q.left q.left ≫ 𝒞.hom = pullback.fst q.left q.left ≫ 𝒞.hom
    rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc])
  have : Flat A.hom := by
    change Flat (pullback.fst q.left q.left ≫ 𝒞.hom)
    infer_instance
  have hq : b₁ ≫ q = b₂ ≫ q := Over.OverMorphism.ext pullback.condition
  have hb : b₁ ≫ g = b₂ ≫ g := by
    apply OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective (K := k)
      A 𝒴'
    change (genericFibre O).map (b₁ ≫ g) = (genericFibre O).map (b₂ ≫ g)
    rw [Functor.map_comp, Functor.map_comp, ← hT, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hq]
  have hw : ∀ {Z : Scheme} (g₁ g₂ : Z ⟶ 𝒞.left), g₁ ≫ q.left = g₂ ≫ q.left →
      g₁ ≫ g.left = g₂ ≫ g.left := by
    intro Z g₁ g₂ h
    have h₁ : pullback.lift g₁ g₂ h ≫ b₁.left = g₁ := pullback.lift_fst _ _ _
    have h₂ : pullback.lift g₁ g₂ h ≫ b₂.left = g₂ := pullback.lift_snd _ _ _
    calc g₁ ≫ g.left = (pullback.lift g₁ g₂ h ≫ b₁.left) ≫ g.left := by rw [h₁]
      _ = (pullback.lift g₁ g₂ h ≫ b₂.left) ≫ g.left := by
        rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, hb]
      _ = g₂ ≫ g.left := by rw [h₂]
  have hτ : q.left ≫ EffectiveEpi.desc q.left g.left hw = g.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk (EffectiveEpi.desc q.left g.left hw) ?_, Over.OverMorphism.ext hτ⟩
  rw [← cancel_epi q.left, ← Category.assoc, hτ, Over.w g, Over.w q]

end LocalCover.GoodModels

namespace SplitLocal

open LocalCover CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **The finite étale cover `𝒴_n → 𝒳`** (splitlocal.tex l.23–28): push out the finite flat
division torsor `𝒞_{p^n} → 𝒳` (`GoodModels.divisionTorsor`, a torsor under `G = 𝒜[p^n]`) by the
finite étale quotient `G → G^ét` of the connected–étale sequence `0 → G^0 → G → G^ét → 0` over the
complete discrete valuation ring `O_k` (l.15–16, citing Tate, *p-divisible groups*, Proc. Conf.
Local Fields, Driebergen 1966). Concretely, `[p^n] = ψ ∘ φ` with `φ : 𝒜 → 𝒜/G^0` finite, flat
and surjective, and `ψ : 𝒜/G^0 → 𝒜` finite étale with kernel `G^ét`. Then `𝒴 = 𝒳 ×_{𝒜,ψ} 𝒜/G^0`
is finite étale over `𝒳`, and `q = (id, φ) : 𝒞_{p^n} → 𝒴` is a base change of `φ`, since
`𝒞_{p^n} = 𝒴 ×_{𝒜/G^0,φ} 𝒜`. The `ℂ_p`-points of `G^0` are the points of `A[p^n]` that reduce to
zero: the image of `L` in `T/p^nT`, since the kernel of reduction on `A[p^∞](ℂ_p)` is divisible.
So the generic fibre of `q` is the quotient of `C_{p^n}` by these translations, and it is
identified with `Y_n` under `C_{p^n}` by the universal property of `qY`. For `n = 0` everything is
trivial: `𝒴 = 𝒞_1 = 𝒳`.

This needs further decomposition: the connected–étale sequence of `𝒜[p^n]` over the henselian
ring `O_k`, the quotient `𝒜 → 𝒜/G^0` (openai/math has quotients of abelian schemes by finite
locally free subgroups, `AbelianScheme.IsogenyQuotient.IsogenyComplement`), and the
identification of the generic fibre. -/
theorem exists_finiteEtaleCover (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {n : ℕ} (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n) :
    ∃ (𝒴 : Over (Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))) (f : 𝒴 ⟶ 𝒢.curve.sch)
      (q : 𝒢.divisionTorsor (p ^ n) ⟶ 𝒴) (e : (genericFibre _).obj 𝒴 ≅ qY.curve.toOver),
      IsFinite f.left ∧ Etale f.left ∧ IsFinite q.left ∧ Flat q.left ∧ Surjective q.left ∧
        q ≫ f = 𝒢.torsorToCurve (p ^ n) ∧
        (𝒢.torsorGenericIso (p ^ n)).inv ≫ (genericFibre _).map q ≫ e.hom = qY.π := by
  sorry

/-- **The good étale tower, for any map `Y_n → Y_b` under `C_{p^n} → C_{p^b}`** (splitlocal.tex
l.22–33): `Y_b` and `Y_n` have good models `𝒴_b`, `𝒴_n` over `O_k` with an étale morphism
`𝒴_n → 𝒴_b` whose generic fibre is the given map `T`.

The models are the finite étale covers of `exists_finiteEtaleCover`
(`GoodModels.goodModelOfEtale`). The map `𝒞_{p^n} → 𝒞_{p^b} → 𝒴_b` descends along `𝒞_{p^n} → 𝒴_n`
(`GoodModels.exists_comp_eq_of_generic`), and the result is a morphism of étale covers of `𝒳`,
hence étale. -/
theorem exists_goodEtaleTower_of_comp_eq
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b n : ℕ} (hbn : b ≤ n)
    (qYb : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b)
    (qYn : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (T : qYn.curve.toOver ⟶ qYb.curve.toOver)
    (hT : qYn.π ≫ T = LocalCover.map 𝒥 z (pow_mul_pow_sub p hbn).symm ≫ qYb.π) :
    ∃ (𝒴b : qYb.curve.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
      (𝒴n : qYn.curve.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
      (τ : 𝒴n.sch ⟶ 𝒴b.sch), Etale τ.left ∧
        𝒴n.generic.inv ≫ (genericFibre _).map τ ≫ 𝒴b.generic.hom = T := by
  obtain ⟨𝒴b, fb, qb, eb, _, _, -, -, -, hqfb, hπb⟩ := exists_finiteEtaleCover p 𝒥 z 𝒢 qYb
  obtain ⟨𝒴n, fn, qn, en, _, hfn, _, _, _, hqfn, hπn⟩ := exists_finiteEtaleCover p 𝒥 z 𝒢 qYn
  have h : p ^ n = p ^ b * p ^ (n - b) := (pow_mul_pow_sub p hbn).symm
  have : Flat (𝒢.divisionTorsor (p ^ n)).hom := by
    rw [← Over.w qn, ← Over.w fn]
    infer_instance
  have : IsSeparated 𝒴b.hom := by
    rw [← Over.w fb]
    infer_instance
  -- The generic fibre of `𝒞_{p^n} → 𝒞_{p^b} → 𝒴_b` factors through `𝒞_{p^n} → 𝒴_n`.
  have hgen : (genericFibre _).map qn ≫ en.hom ≫ T ≫ eb.inv =
      (genericFibre _).map (𝒢.torsorMap h ≫ qb) := by
    rw [Functor.map_comp, (Iso.eq_comp_inv _).mpr (𝒢.torsorMap_generic h),
      ← cancel_epi (𝒢.torsorGenericIso (p ^ n)).inv, reassoc_of% hπn, reassoc_of% hT, ← hπb]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  obtain ⟨τ, hτ⟩ := GoodModels.exists_comp_eq_of_generic qn (𝒢.torsorMap h ≫ qb) _ hgen
  have hτf : τ ≫ fb = fn := by
    have : Epi qn := Over.epi_of_epi_left qn
    rw [← cancel_epi qn, reassoc_of% hτ, hqfb, GoodModels.torsorMap_toCurve, hqfn]
  refine ⟨𝒢.goodModelOfEtale fb eb, 𝒢.goodModelOfEtale fn en, τ, ?_, ?_⟩
  · have : Etale (τ.left ≫ fb.left) := by
      rw [← Over.comp_left, hτf]
      exact hfn
    exact Etale.of_comp τ.left fb.left
  · change en.inv ≫ (genericFibre _).map τ ≫ eb.hom = T
    apply qYn.hom_ext
    rw [← hπn, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, hτ,
      ← hgen]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SplitLocal

end SectionConjecture
