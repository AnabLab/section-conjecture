import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.LiftsTorsor
import SectionConjecture.PartI.SplitField.Cover
import SectionConjecture.PartI.SplitLocal
import SectionConjecture.PartI.SplitNear.EtaleFactor
import SectionConjecture.PartI.SplitNear.KernelQuotient
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.ConnectedKernel
import SectionConjecture.Standard.SmoothProperFibres
import OAI.AlgebraicGeometry.AbelianScheme.HomExtension

/-!
# The good étale tower `𝒴_n → 𝒴_b` (#1764)

Draft §4, `splitlocal.tex` l.22–33: the steps of `SplitLocal.exists_goodEtaleTower` in
`SplitNear/DiskLift.lean`, which imports this file.

* `GoodModels.divisionTorsor`: the division torsor `𝒞_N = 𝒳 ×_{𝒜,[N]} 𝒜` over `O`, with
  `GoodModels.torsorGenericIso`, the identification of its generic fibre with the local cover
  `C_N`, and the maps `GoodModels.torsorMap : 𝒞_N → 𝒞_{N'}` for `N = N' d`;
* `SplitLocal.exists_finiteEtaleCover` (l.23–28): the push-out of `𝒞_{p^n} → 𝒳` by the finite
  étale quotient of `𝒜[p^n]`, a finite étale cover `𝒴_n → 𝒳` with generic fibre `Y_n`. With
  `[p^n] = ψ ∘ φ` (`AV.exists_etaleFactor_pow` in `SplitNear/EtaleFactor.lean`), it is
  `𝒴_n = 𝒳 ×_{𝒜,ψ} 𝒜'`, and `GoodModels.torsorPushout : 𝒞_{p^n} → 𝒴_n` is a base change of `φ`
  (`GoodModels.torsorPushout_isPullback`); its generic fibre is `C_{p^n} → Y_n`
  (`SplitLocal.exists_genericIso_torsorPushout`). The points of `A[p^n]` that `φ` kills are those
  that reduce to zero (`Standard.reduction_eq_zero_of_comp_eq_one` and
  `Standard.comp_eq_one_of_reduction_eq_zero`), that is the image of `L`
  (`SplitLocal.mem_subgroupOf_connected_iff`), and the generic fibre of `(id, φ)` is the quotient
  by the points that `φ` kills (`SplitLocal.exists_genericIso_of_ker`);
* `GoodModels.goodModelOfEtale` (l.29–31): such a cover is a good model of its generic fibre, by
  `Standard.geometricallyConnected_of_smooth_of_isProper`;
* `GoodModels.exists_comp_eq_of_generic`: descent of morphisms along the finite flat surjection
  `𝒞_{p^n} → 𝒴_n`, from openai/math's descent of generic maps along flat covers;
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

/-- The identification of the generic fibre of `𝒜` with `A` is a homomorphism. -/
theorem isMonHom_jacGeneric : IsMonHom 𝒢.jacGeneric.hom := by
  have : IsMonHom (jacSelfIso 𝒥).hom := SplitPieces.isMonHom_baseChangeSelf_hom 𝒥.J
  have : IsMonHom 𝒢.jac.generic.hom := 𝒢.jac.isMonHom_generic
  exact inferInstanceAs (IsMonHom (𝒢.jac.generic.hom ≫ (jacSelfIso 𝒥).inv))

/-- **The generic fibre of a morphism on points.** Let `φ : 𝒜 → 𝒜'` be a morphism over `O`. The
image under `φ` of a point `t ∈ J(Ω)`, viewed in `𝒜`, corresponds to the image of `t` under the
generic fibre `A → A'_k` of `φ`. -/
theorem genericPoint_comp {Ω : Type} [Field Ω] [Algebra k Ω] {𝒜' : Over (Spec (.of O))}
    (φ : 𝒢.jac.sch ⟶ 𝒜') (t : (ofTC 𝒥.J).Point Ω) :
    Additive.toMul (𝒢.jac.genericPoint t) ≫ φ = SAV.AbVar.GoodModel.specGeneric O Ω ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))).homEquiv _ _).symm
        (pointMorph 𝒥 k t ≫ 𝒢.jacGeneric.inv ≫ (genericFibre O).map φ) := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap O k)))
  -- `pointMorph t` is `t` under `A = J`.
  have ht : pointMorph 𝒥 k t ≫ (jacSelfIso 𝒥).hom = Additive.toMul t := by
    rw [comp_jacSelfIso]
    change overMapSelf _ ≫ homEquivMul _ _ ((homEquivMul _ _).symm (specTower ≫ ptHom 𝒥 t)) = _
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  change (SAV.AbVar.GoodModel.specGeneric O Ω ≫ (adj.homEquiv _ _).symm
    (Additive.toMul t ≫ 𝒢.jac.generic.inv)) ≫ φ = _
  rw [Category.assoc, ← adj.homEquiv_naturality_right_symm, ← ht]
  simp only [jacGeneric, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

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
factors through `q`: the generic map descends to some `τ : 𝒴 → 𝒴'`
(`OAI.AlgebraicGeometry.AbelianScheme.HomExtension.descend_generic_map_from_flat_cover`), and
`q ≫ τ = g` because both have the same generic fibre and `𝒞` is flat over `O`
(`OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective`). -/
theorem exists_comp_eq_of_generic {𝒞 𝒴 𝒴' : Over (Spec (.of O))} (q : 𝒞 ⟶ 𝒴)
    [QuasiCompact q.left] [Flat q.left] [Surjective q.left] [Flat 𝒞.hom] [IsSeparated 𝒴'.hom]
    (g : 𝒞 ⟶ 𝒴') (T : (genericFibre O).obj 𝒴 ⟶ (genericFibre O).obj 𝒴')
    (hT : (genericFibre O).map q ≫ T = (genericFibre O).map g) :
    ∃ τ : 𝒴 ⟶ 𝒴', q ≫ τ = g := by
  obtain ⟨τ, hτ⟩ :=
    OAI.AlgebraicGeometry.AbelianScheme.HomExtension.descend_generic_map_from_flat_cover (K := k)
      q T g hT
  refine ⟨τ, OAI.AlgebraicGeometry.AbelianScheme.HomExtension.generic_fiber_map_injective
    (K := k) 𝒞 𝒴' ?_⟩
  rw [Functor.map_comp, hτ]
  exact hT

/-! ### The push-out of the division torsor by an isogeny -/

section Pushout

variable {𝒜' : Over (Spec (.of O))} {N : ℕ} (φ : 𝒢.jac.sch ⟶ 𝒜') (ψ : 𝒜' ⟶ 𝒢.jac.sch)
  (h : φ ≫ ψ = 𝒢.mulMap N)

/-- **The map `𝒞_N → 𝒳 ×_{𝒜,ψ} 𝒜'`, `(x, u) ↦ (x, φ u)`**, for `[N] = ψ ∘ φ` (splitlocal.tex
l.22–24: the push-out of the division torsor). -/
def torsorPushout : 𝒢.divisionTorsor N ⟶ pullback 𝒢.abel ψ :=
  pullback.lift (𝒢.torsorToCurve N) (𝒢.torsorToJac N ≫ φ) (by
    rw [torsorToCurve_abel, Category.assoc, h])

/-- `𝒞_N → 𝒳 ×_{𝒜,ψ} 𝒜'` commutes with the projections to `𝒳`. -/
@[reassoc (attr := simp)]
theorem torsorPushout_fst :
    𝒢.torsorPushout φ ψ h ≫ pullback.fst _ _ = 𝒢.torsorToCurve N :=
  pullback.lift_fst _ _ _

/-- `𝒞_N → 𝒳 ×_{𝒜,ψ} 𝒜'` is `φ` on the second coordinate. -/
@[reassoc (attr := simp)]
theorem torsorPushout_snd :
    𝒢.torsorPushout φ ψ h ≫ pullback.snd _ _ = 𝒢.torsorToJac N ≫ φ :=
  pullback.lift_snd _ _ _

/-- **`𝒞_N → 𝒳 ×_{𝒜,ψ} 𝒜'` is a base change of `φ`**: pasting with the square of
`𝒳 ×_{𝒜,ψ} 𝒜'` gives the square of `𝒞_N = 𝒳 ×_{𝒜,[N]} 𝒜`, so `𝒞_N = (𝒳 ×_{𝒜,ψ} 𝒜') ×_{𝒜',φ} 𝒜`. -/
theorem torsorPushout_isPullback :
    IsPullback (𝒢.torsorPushout φ ψ h) (𝒢.torsorToJac N) (pullback.snd 𝒢.abel ψ) φ := by
  refine IsPullback.of_right ?_ (𝒢.torsorPushout_snd φ ψ h) (IsPullback.of_hasPullback 𝒢.abel ψ)
  rw [torsorPushout_fst, h]
  exact IsPullback.of_hasPullback 𝒢.abel (𝒢.mulMap N)

end Pushout

end LocalCover.GoodModels

namespace SplitLocal

open LocalCover CpExt

/-! ### The image of `L` in `J[p^n](Ω)` -/

section ConnectedPoints

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] {X : SmoothProjCurve k}
  {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O}

/-- **The image of `L` in `J[p^n](Ω)` is the set of `p^n`-torsion points that reduce to zero**
(splitlocal.tex l.15–21). `L` is the kernel of the reduction `T → U` on Tate modules, which is
onto (`Standard.tateReduction_surjective`), and `T → J[p^n](Ω)` is onto as `Ω` is algebraically
closed. If `t = τ mod p^n` reduces to zero, then the reduction of `τ` is `p^n u = p^n (σ mod L)`,
and `τ - p^n σ ∈ L` maps to `t`. -/
theorem mem_subgroupOf_connected_iff {n : ℕ} (t : Torsion 𝒥 Ω (p ^ n)) :
    t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n ↔
      𝒢.jac.reduction hV (t : (ofTC 𝒥.J).Point Ω) = 0 := by
  have hpn : ((p : ℤ_[p]) ^ n) = ((p ^ n : ℕ) : ℤ_[p]) := by push_cast; rfl
  -- Reduction commutes with the projection to level `n`.
  have hred (τ : tate 𝒥 Ω p) :
      𝒢.jac.reduction hV (torsionPoint 𝒥 p n τ : (ofTC 𝒥.J).Point Ω) =
        (TauCeti.TateModule.proj n (𝒢.jac.tateReduction hV p τ) : 𝒢.jac.PointOf _) :=
    rfl
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [hred]
    have h0 : 𝒢.jac.tateReduction hV p τ = 0 := hτ
    rw [h0, map_zero]
    rfl
  · intro ht
    obtain ⟨r, hr⟩ := AV.tate_card (ofTC 𝒥.J) Ω p
    obtain ⟨τ₀, hτ₀⟩ := TauCeti.TateModule.proj_surjective
      (TauCeti.TateModule.tateModuleTransition_surjective_of_natCard
        (Fact.out : p.Prime).ne_zero hr) n t
    have hu : TauCeti.TateModule.proj n (𝒢.jac.tateReduction hV p τ₀) = 0 := by
      apply Subtype.ext
      have h := hred τ₀
      rw [show torsionPoint 𝒥 p n τ₀ = t from hτ₀, ht] at h
      exact h.symm
    obtain ⟨u', hu'⟩ := exists_eq_pow_smul_of_proj_eq_zero hu
    obtain ⟨σ, hσ⟩ := Standard.tateReduction_surjective 𝒢.jac hV p u'
    refine ⟨τ₀ - ((p : ℤ_[p]) ^ n) • σ, ?_, ?_⟩
    · change 𝒢.jac.tateReduction hV p (τ₀ - ((p : ℤ_[p]) ^ n) • σ) = 0
      rw [map_sub, map_smul, hσ, ← hu', sub_self]
    · change torsionPoint 𝒥 p n (τ₀ - ((p : ℤ_[p]) ^ n) • σ) = t
      have h0 : torsionPoint 𝒥 p n (((p : ℤ_[p]) ^ n) • σ) = 0 := by
        apply Subtype.ext
        rw [hpn, Nat.cast_smul_eq_nsmul, map_nsmul, AddSubgroup.coe_nsmul]
        exact AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n σ).2
      rw [map_sub, h0, sub_zero]
      exact hτ₀

end ConnectedPoints

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

-- The statement keeps `[FiniteDimensional ℚ_[p] k]` and `[IsScalarTower ℚ_[p] k ℂ_[p]]`, although
-- the proof does not use them.
set_option linter.unusedSectionVars false in
/-- **The generic fibre of the push-out is the quotient by the kernel of `φ`** (splitlocal.tex
l.22–26). Let `[N] = ψ ∘ φ` on `𝒜`, with `φ : 𝒜 → 𝒜'` a finite flat surjective homomorphism, and
suppose that `H ⊆ J[N](ℂ_p)` is the set of `N`-torsion points that `φ` kills. Then the generic fibre
of `𝒴 = 𝒳 ×_{𝒜,ψ} 𝒜'` is the quotient `C_N / H`, under `C_N` and the map `(id, φ) : 𝒞_N → 𝒴`
(`GoodModels.torsorPushout`).

The map `(id, φ)` is a base change of `φ` (`GoodModels.torsorPushout_isPullback`), so its generic
fibre is finite, flat and surjective, and a torsor under the kernel `K` of `φ_k : A → A'_k`. As `k`
has characteristic `0`, `K` is finite étale, so over the algebraically closed field `ℂ_p` it is the
constant group `K(ℂ_p) = H`: every point of `K` is `N`-torsion, since `ψ ∘ φ = [N]`. The map
`(id, φ)_k` is invariant under the translations by `H`, since `φ` kills them, so it factors through
`π : C_N → C_N / H`. Conversely, after base change to `ℂ_p` the fibres of `(id, φ)_k` are the
`H`-orbits, on which `π` is constant. So `π` descends along the fpqc covering `(id, φ)_k`, and the
two maps are inverse to each other.

Proof: from `CoverQuotient.exists_iso_of_isPullback` (`SplitNear/KernelQuotient.lean`: the torsor
structure of `(id, φ)_k`, the constancy of `K` over `ℂ_p` and the descent of `π`). The generic fibre
of `𝒴` is `X ×_{A,ψ_k} A'_k`, and `φ` kills the same points as its generic fibre
(`GoodModels.genericPoint_comp`). -/
theorem exists_genericIso_of_ker (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {N : ℕ} {H : AddSubgroup (Torsion 𝒥 ℂ_[p] N)} (q : CoverQuotient 𝒥 z ℂ_[p] N H)
    {𝒜' : Over (Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))} [GrpObj 𝒜']
    (φ : 𝒢.jac.sch ⟶ 𝒜') (ψ : 𝒜' ⟶ 𝒢.jac.sch) [IsMonHom φ] [IsMonHom ψ] [IsFinite φ.left]
    [Flat φ.left] [Surjective φ.left] (h : φ ≫ ψ = 𝒢.mulMap N)
    (hH : ∀ t : Torsion 𝒥 ℂ_[p] N,
      t ∈ H ↔ Additive.toMul (𝒢.jac.genericPoint (t : (ofTC 𝒥.J).Point ℂ_[p])) ≫ φ = 1) :
    ∃ e : (genericFibre _).obj (pullback 𝒢.abel ψ) ≅ q.curve.toOver,
      (𝒢.torsorGenericIso N).inv ≫ (genericFibre _).map (𝒢.torsorPushout φ ψ h) ≫ e.hom = q.π := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let F := genericFibre (placeSubring p (algebraMap k ℂ_[p]))
  -- The generic fibres `A → A'_k → A` of `φ` and `ψ`.
  have : IsMonHom 𝒢.jacGeneric.hom := 𝒢.isMonHom_jacGeneric
  let φk : (LocalCover.jac 𝒥 k).toOver ⟶ F.obj 𝒜' := 𝒢.jacGeneric.inv ≫ F.map φ
  let ψk : F.obj 𝒜' ⟶ (LocalCover.jac 𝒥 k).toOver := F.map ψ ≫ 𝒢.jacGeneric.hom
  have hφψ : φk ≫ ψk = LocalCover.mulMap 𝒥 k N := by
    simp only [φk, ψk, Category.assoc]
    rw [← F.map_comp_assoc, h, 𝒢.mulMap_jacGeneric, Iso.inv_hom_id_assoc]
  have : IsMonHom φk := inferInstanceAs (IsMonHom (_ ≫ _))
  have : IsMonHom ψk := inferInstanceAs (IsMonHom (_ ≫ _))
  have : IsIso 𝒢.jacGeneric.inv.left := (Over.forget _).map_isIso 𝒢.jacGeneric.inv
  have : IsFinite (F.map φ).left := MorphismProperty.overPullbackMap (P := @IsFinite) _ φ ‹_›
  have : Flat (F.map φ).left := MorphismProperty.overPullbackMap (P := @Flat) _ φ ‹_›
  have : Surjective (F.map φ).left := MorphismProperty.overPullbackMap (P := @Surjective) _ φ ‹_›
  have : IsFinite φk.left := inferInstanceAs (IsFinite (𝒢.jacGeneric.inv.left ≫ (F.map φ).left))
  have : Flat φk.left := inferInstanceAs (Flat (𝒢.jacGeneric.inv.left ≫ (F.map φ).left))
  have : Surjective φk.left :=
    inferInstanceAs (Surjective (𝒢.jacGeneric.inv.left ≫ (F.map φ).left))
  -- The generic fibre of `𝒴 = 𝒳 ×_{𝒜,ψ} 𝒜'` is `X ×_{A,ψ_k} A'_k`.
  have hP : IsPullback (F.map (pullback.fst 𝒢.abel ψ) ≫ 𝒢.curveGeneric.hom)
      (F.map (pullback.snd 𝒢.abel ψ)) (abelEmbedding 𝒥 z) ψk :=
    ((IsPullback.of_hasPullback 𝒢.abel ψ).map F).of_iso (Iso.refl _) 𝒢.curveGeneric (Iso.refl _)
      𝒢.jacGeneric (by simp) (by simp) 𝒢.abel_jacGeneric (by simp [ψk])
  -- `φ` kills the same points as its generic fibre.
  have hiso : IsIso (SAV.AbVar.GoodModel.specGeneric (placeSubring p (algebraMap k ℂ_[p])) ℂ_[p]) :=
    (Over.isoMk (f := specOver _) (g := (Over.map _).obj (SAV.spec k ℂ_[p])) (Iso.refl _)
      (Over.w (SAV.AbVar.GoodModel.specGeneric _ ℂ_[p]))).isIso_hom
  obtain ⟨e, he⟩ := q.exists_iso_of_isPullback φk hφψ
    (fun t ↦ (hH t).trans (by
      rw [𝒢.genericPoint_comp, ← MonObj.comp_one (SAV.AbVar.GoodModel.specGeneric _ _),
        cancel_epi]
      exact adjunction_homEquiv_symm_eq_one_iff _ _)) hP
    (r := (𝒢.torsorGenericIso N).inv ≫ F.map (𝒢.torsorPushout φ ψ h))
    (by
      rw [Category.assoc, ← F.map_comp_assoc, GoodModels.torsorPushout_fst, Iso.inv_comp_eq,
        GoodModels.torsorGenericIso_hom_toCurve])
    (by
      rw [Category.assoc, ← F.map_comp, GoodModels.torsorPushout_snd, Iso.inv_comp_eq,
        F.map_comp]
      simp only [φk]
      rw [GoodModels.torsorGenericIso_hom_toJac_assoc, Iso.hom_inv_id_assoc])
  exact ⟨e, (Category.assoc _ _ _).symm.trans he⟩

/-- **The generic fibre of the push-out is `Y_n`** (splitlocal.tex l.14–26). Let `[p^n] = ψ ∘ φ`
on `𝒜`, with `φ : 𝒜 → 𝒜'` a finite flat surjective homomorphism with connected kernel and
`ψ : 𝒜' → 𝒜` a finite étale homomorphism (`AV.exists_etaleFactor_pow`). Then the generic fibre of
`𝒴 = 𝒳 ×_{𝒜,ψ} 𝒜'` is `Y_n`, under `C_{p^n}` and the map `(id, φ) : 𝒞_{p^n} → 𝒴`
(`GoodModels.torsorPushout`).

The kernel of `φ` is the connected component `G⁰` of `G = 𝒜[p^n]`. It lies in `G⁰` since it is
connected, and it contains `G⁰`, since `φ` maps `G⁰` into the kernel of `ψ`, which is étale, so
that its unit section is open and closed. The `ℂ_p`-points of `G⁰` are the points of `A[p^n]` that
reduce to zero. These form the image of `L` in `T/p^nT`, as `T → U` is onto (l.14–22,
`Standard.tateReduction_surjective`). The generic fibre of `(id, φ)` is a base change of that of
`φ`, the quotient by `G⁰`, so it is the quotient of `C_{p^n}` by the translations by the image of
`L`, which `qY` is. For `n = 0` the kernel of `φ` and the image of `L` are trivial.

Proof: by `exists_genericIso_of_ker`, it suffices that the `p^n`-torsion points of `A(ℂ_p)` that
`φ` kills are the image of `L`, that is (`mem_subgroupOf_connected_iff`) the points that reduce to
zero. Those that `φ` kills reduce to zero, as the kernel of `φ` is connected
(`Standard.reduction_eq_zero_of_comp_eq_one`). Conversely, `φ` kills those that reduce to zero, as
the kernel of `ψ` is étale (`Standard.comp_eq_one_of_reduction_eq_zero`). -/
theorem exists_genericIso_torsorPushout
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {n : ℕ}
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    {𝒜' : Over (Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))} [GrpObj 𝒜']
    (φ : 𝒢.jac.sch ⟶ 𝒜') (ψ : 𝒜' ⟶ 𝒢.jac.sch) [IsMonHom φ] [IsMonHom ψ] [IsFinite φ.left]
    [Flat φ.left] [Surjective φ.left] [IsFinite ψ.left] [Etale ψ.left]
    (h : φ ≫ ψ = 𝒢.mulMap (p ^ n)) (hφ : ConnectedSpace (pullback φ η[𝒜']).left) :
    ∃ e : (genericFibre _).obj (pullback 𝒢.abel ψ) ≅ qY.curve.toOver,
      (𝒢.torsorGenericIso (p ^ n)).inv ≫ (genericFibre _).map (𝒢.torsorPushout φ ψ h) ≫
        e.hom = qY.π := by
  have := CpExt.henselianLocalRing_placeSubring p (k := k)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : IsSeparated 𝒜'.hom := by
    rw [← Over.w ψ]
    infer_instance
  have hpow : φ ≫ ψ = 𝟙 𝒢.jac.sch ^ (p ^ n) := h
  refine exists_genericIso_of_ker p 𝒥 z 𝒢 qY φ ψ h fun t => ?_
  rw [mem_subgroupOf_connected_iff]
  have htN : (p ^ n) • (t : (ofTC 𝒥.J).Point ℂ_[p]) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp t.2
  exact ⟨Standard.comp_eq_one_of_reduction_eq_zero 𝒢.jac _ φ ψ hpow _ htN,
    Standard.reduction_eq_zero_of_comp_eq_one 𝒢.jac _ φ hφ _⟩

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

Proof: from `AV.exists_etaleFactor_pow` (the connected–étale sequence,
`Standard.exists_connected_etale_sequence`, and openai/math's quotient `𝒜 → 𝒜/G^0`) and
`exists_genericIso_torsorPushout` (the generic fibre). -/
theorem exists_finiteEtaleCover (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {n : ℕ} (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n) :
    ∃ (𝒴 : Over (Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))) (f : 𝒴 ⟶ 𝒢.curve.sch)
      (q : 𝒢.divisionTorsor (p ^ n) ⟶ 𝒴) (e : (genericFibre _).obj 𝒴 ≅ qY.curve.toOver),
      IsFinite f.left ∧ Etale f.left ∧ IsFinite q.left ∧ Flat q.left ∧ Surjective q.left ∧
        q ≫ f = 𝒢.torsorToCurve (p ^ n) ∧
        (𝒢.torsorGenericIso (p ^ n)).inv ≫ (genericFibre _).map q ≫ e.hom = qY.π := by
  have := CpExt.henselianLocalRing_placeSubring p (k := k)
  obtain ⟨𝒜', _, φ, ψ, _, _, _, _, _, _, _, h, hφ⟩ :=
    AV.exists_etaleFactor_pow 𝒢.jac.sch (pow_pos (Fact.out : p.Prime).pos n)
  have h : φ ≫ ψ = 𝒢.mulMap (p ^ n) := h
  obtain ⟨e, he⟩ := exists_genericIso_torsorPushout p 𝒥 z 𝒢 qY φ ψ h hφ
  have hf := (Over.forget _).map_isPullback (IsPullback.of_hasPullback 𝒢.abel ψ)
  have hq := (Over.forget _).map_isPullback (𝒢.torsorPushout_isPullback φ ψ h)
  exact ⟨pullback 𝒢.abel ψ, pullback.fst _ _, 𝒢.torsorPushout φ ψ h, e,
    MorphismProperty.of_isPullback (P := @IsFinite) hf.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Etale) hf.flip ‹_›,
    MorphismProperty.of_isPullback (P := @IsFinite) hq.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Flat) hq.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Surjective) hq.flip ‹_›, 𝒢.torsorPushout_fst φ ψ h, he⟩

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
