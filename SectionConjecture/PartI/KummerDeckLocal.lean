import SectionConjecture.PartI.CoordEndo
import SectionConjecture.PartI.KummerDeckTranslate
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.MetroLocal
import SectionConjecture.PartI.RetainedComparison

/-!
# The deck transformations of `C_{n,K̄}` over a local field

Ingredients of `CoverTower.exists_localKummer_autAction_eq_deckTate` (`KummerGraphGeom.lean`;
draft §5, splitglobal.tex l.15–20 and l.174–183). Fix a field `k` over `K` (in the draft the
completion `K_v`), a field `Ω` over `k` and a `K`-embedding `e : K̄ → Ω`, in the draft
`j ∘ ι_K`. Points and automorphisms over `K̄` are carried to `Ω` along `e`.

* `SmoothProjCurve.exists_aut_baseChange`: an automorphism `σ` of `Y_{K̄}` has a base change
  `σ'` to `(Y_k)_Ω` along `e`.
* `SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward`: for maps `Y_k → C → D` over
  `k`, the composite of the point maps of the pushforwards over `k̄`, read in `J_D(Ω)` along
  `j : k̄ → Ω`, is the point map of the pushforward along the base change to `Ω`.

Stated with `sorry`:
* `CoverTower.deck_baseChange_comp_eq_translateT`: a map `C_{n,k} → X_k ×_{J,[p^n]} J` over `X_k`
  carries the base change of the deck transformation `τ_n(t)` to the translation by the image of
  `t`;
* `SmoothProjCurve.AbelJacobiSystem.symm_toBaseChange_endPointHom_autAction`: the pushforward
  along `σ` on `J_Y(K̄)` and the pushforward along its base change `σ'` on `J_{Y_k}(Ω)` agree
  along `e`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory Limits AlgebraicGeometry TauCeti LocalCover

local notation "k̄" => AlgebraicClosure

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {Ω : Type} [Field Ω]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

namespace SmoothProjCurve

/-- **Base change of an automorphism of `Y_{K̄}` along `e : K̄ → Ω`**: there is an automorphism
`σ'` of `(Y_k)_Ω` lying over `σ` under the projection `(Y_k)_Ω ≅ Y_Ω → Y_{K̄}`. It is the
pullback of `σ` along `Spec Ω → Spec K̄`, read on `(Y_{K̄})_Ω ≅ Y_Ω ≅ (Y_k)_Ω` (`bcComp`,
`curveTowerIso`). -/
theorem exists_aut_baseChange (Y : SmoothProjCurve K) (e : k̄ K →ₐ[K] Ω)
    (σ : Aut (Y.baseChange (k̄ K))) :
    ∃ σ' : Aut ((Y.baseChangeCurve k).baseChange Ω),
      σ'.hom.left ≫ (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e =
        (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e ≫ σ.hom.left := by
  refine ⟨curveTowerIso k Ω Y ≪≫ (bcComp e Y.toOver).symm ≪≫
    (Over.pullback (specOf e)).mapIso σ ≪≫ bcComp e Y.toOver ≪≫ (curveTowerIso k Ω Y).symm, ?_⟩
  have h₀ : (curveTowerIso k Ω Y).inv.left ≫ (curveTowerIso k Ω Y).hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have h₁ : (bcComp e Y.toOver).inv.left ≫
      pullback.fst ((baseChangeOver K (k̄ K)).obj Y.toOver).hom (specOf e) =
        baseChangeProj Y.toOver e := by
    rw [← bcComp_hom_baseChangeProj e (X := Y), ← Category.assoc, ← Over.comp_left,
      Iso.inv_hom_id, Over.id_left, Category.id_comp]
  have h₂ : ((Over.pullback (specOf e)).map σ.hom).left ≫
      pullback.fst ((baseChangeOver K (k̄ K)).obj Y.toOver).hom (specOf e) =
        pullback.fst ((baseChangeOver K (k̄ K)).obj Y.toOver).hom (specOf e) ≫ σ.hom.left := by
    simp only [Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  show ((curveTowerIso k Ω Y).hom ≫ (bcComp e Y.toOver).inv ≫
      (Over.pullback (specOf e)).map σ.hom ≫ (bcComp e Y.toOver).hom ≫
        (curveTowerIso k Ω Y).inv).left ≫ (curveTowerIso k Ω Y).hom.left ≫
          baseChangeProj Y.toOver e = _
  simp only [Over.comp_left, Category.assoc]
  rw [reassoc_of% h₀, bcComp_hom_baseChangeProj, h₂, reassoc_of% h₁]

namespace AbelJacobiSystem

/-- **The comparison of Jacobian points along `Y_k → C → D`, read over `Ω`.** For maps
`π₁ : Y_k → C` and `π₂ : C → D` over `k` and `j : k̄ → Ω` over `k`, the image in `J_D(Ω)`, along
`j`, of a point of `J_Y(K̄)` under `ψ : K̄ → k̄`, `J_Y(k̄) = J_{Y_k}(k̄)` and the point maps of the
pushforwards `π₁_*` and `π₂_*`, is the point map of the pushforward along `(π₂ ∘ π₁)_Ω`, at any
base point `y₀`, applied to the image of the point along `j ∘ ψ`. This uses functoriality of the
pushforward (`pushforward_comp`), its base change (`baseChange_pushforward`) and naturality of
point maps (`AbelianVariety.pointHom_map`, `AV.map_toBaseChange`). -/
theorem symm_map_pointHom_pushforward [PerfectField k] {Y : SmoothProjCurve K}
    (𝒥 : Y.AbelJacobiSystem) {C D : SmoothProjCurve k} (𝒥C : C.AbelJacobiSystem)
    (𝒥D : D.AbelJacobiSystem) (π₁ : (Y.baseChangeCurve k).toOver ⟶ C.toOver)
    (π₂ : C.toOver ⟶ D.toOver) (ψ : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω)
    (y₀ : (Y.baseChangeCurve k).Point Ω) (P : (ofTC 𝒥.J).Point (k̄ K)) :
    (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥D.J) Ω).symm ((ofTC 𝒥D.J).map j
      (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥D π₂) (k̄ k)).comp
        ((AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥C π₁) (k̄ k)).comp
          ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC 𝒥.J)).comp
            ((ofTC 𝒥.J).map ψ)))) P)) =
      AbelianVariety.pointHom ((𝒥.baseChange k).pushforwardAt 𝒥D Ω
          (baseChangeMap (π₁ ≫ π₂) Ω) y₀) Ω
        ((AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω).symm
          (AV.toBaseChange (k := k) (ofTC 𝒥.J)
            ((ofTC 𝒥.J).map ((j.restrictScalars K).comp ψ) P))) := by
  have h₁ : (AbelianVariety.pointHom (𝒥C.pushforward 𝒥D π₂) (k̄ k)).comp
      (AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥C π₁) (k̄ k)) =
        AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥D (π₁ ≫ π₂)) (k̄ k) := by
    rw [pushforward_comp, AbelianVariety.pointHom_comp]
  have h₂ : (ofTC (𝒥.baseChange k).J).map j
      (AV.toBaseChange (k := k) (L := k̄ k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map ψ P)) =
        AV.toBaseChange (k := k) (ofTC 𝒥.J)
          ((ofTC 𝒥.J).map ((j.restrictScalars K).comp ψ) P) := by
    rw [SAV.AbVar.map_comp]
    exact AV.map_toBaseChange (ofTC 𝒥.J) j _
  have h₃ : (ofTC 𝒥D.J).map j
      (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥D π₂) (k̄ k)).comp
        ((AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥C π₁) (k̄ k)).comp
          ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC 𝒥.J)).comp
            ((ofTC 𝒥.J).map ψ)))) P) =
      AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥D (π₁ ≫ π₂)) Ω
        (AV.toBaseChange (k := k) (ofTC 𝒥.J)
          ((ofTC 𝒥.J).map ((j.restrictScalars K).comp ψ) P)) := by
    refine (congrArg ((ofTC 𝒥D.J).map j) (DFunLike.congr_fun h₁
      (AV.toBaseChange (k := k) (L := k̄ k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map ψ P)))).trans ?_
    refine (AbelianVariety.pointHom_map _ j _).symm.trans ?_
    exact congrArg (AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥D (π₁ ≫ π₂)) Ω) h₂
  have h₄ := AbelianVariety.baseChangePointEquiv_pointHom_baseChange (k := Ω)
    ((𝒥.baseChange k).pushforward 𝒥D (π₁ ≫ π₂))
    ((AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω).symm
      (AV.toBaseChange (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map ((j.restrictScalars K).comp ψ) P)))
  refine (congrArg (AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥D.J) Ω).symm h₃).trans
    ((AddEquiv.symm_apply_eq _).mpr ?_)
  refine ((congrArg (AbelianVariety.pointHom ((𝒥.baseChange k).pushforward 𝒥D (π₁ ≫ π₂)) Ω)
    (AddEquiv.apply_symm_apply (AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω)
      _).symm).trans h₄.symm).trans ?_
  rw [baseChange_pushforward (𝒥.baseChange k) 𝒥D (π₁ ≫ π₂) Ω y₀]

/-- **Pushforward along an automorphism commutes with base change along `e : K̄ → Ω`.** Let
`σ` be an automorphism of `Y_{K̄}` and `σ'` one of `(Y_k)_Ω` over it (as from
`exists_aut_baseChange`). Then for `P ∈ J_Y(K̄)`, the image along `e` of `σ_* P` in
`J_{Y_k}(Ω)` is `σ'_*` of the image of `P`.

Why it is true: the base change of `σ_* : (J_Y)_{K̄} → (J_Y)_{K̄}` along `e` is a homomorphism of
abelian varieties `(J_Y)_Ω → (J_Y)_Ω` lying over `σ_*`. Composed with the Abel–Jacobi map of `Y_Ω`
at the image of `y`, it is the base change of `AJ_{σ(y)} ∘ σ`, by the coherence of Abel–Jacobi
maps under base change (`abelJacobi_baseChange`), so it is `σ'_*` by the Albanese property of
`(J_Y)_Ω`, after `(Y_k)_Ω ≅ Y_Ω` and `(J_{Y_k})_Ω ≅ (J_Y)_Ω`
(`autAction_baseChange_avTowerIso`). This is the functoriality of the Albanese map of a curve with
respect to extension of the ground field (J. S. Milne, *Jacobian varieties*, in *Arithmetic
geometry* (Storrs, 1984), Springer, 1986, §6, Proposition 6.1 and the remark following it); in the
draft it is used in §5, splitglobal.tex l.174–183, where the deck transformations of `C_{n,K̄}` are
compared with those of `Z_n` over `Ω`.

This needs further decomposition. -/
theorem symm_toBaseChange_endPointHom_autAction {Y : SmoothProjCurve K}
    (𝒥 : Y.AbelJacobiSystem) (e : k̄ K →ₐ[K] Ω) (y : Y.Point (k̄ K))
    (σ : Aut (Y.baseChange (k̄ K))) (y' : (Y.baseChangeCurve k).Point Ω)
    (σ' : Aut ((Y.baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e =
      (curveTowerIso k Ω Y).hom.left ≫ baseChangeProj Y.toOver e ≫ σ.hom.left)
    (P : (ofTC 𝒥.J).Point (k̄ K)) :
    (AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω).symm
        (AV.toBaseChange (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map e
          (AbelianVariety.endPointHom 𝒥.J
            (AlgebraicGeometry.AbelianVariety.End.toHom (𝒥.autAction (k̄ K) y σ)) P))) =
      AbelianVariety.pointHom ((𝒥.baseChange k).pushforwardAt (𝒥.baseChange k) Ω σ'.hom y') Ω
        ((AV.baseChangePointEquiv (k := Ω) ((ofTC 𝒥.J).baseChange k) Ω).symm
          (AV.toBaseChange (k := k) (ofTC 𝒥.J) ((ofTC 𝒥.J).map e P))) := by
  sorry

end AbelJacobiSystem

end SmoothProjCurve

/-! ### The deck transformations on the local cover -/

variable {F : Type} [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p)

/-- **Under a map `C_{n,k} → X_k ×_{J,[p^n]} J` over `X_k`, the deck transformations of `C_n`
are the translations** (draft §5, splitglobal.tex l.15–20: at a place where `s_p` comes from a
local point `z`, "`C_n` identifies with the pullback of `[p^n]` by the Abel map based at that
point"; intnorms.tex l.10–13 for the cover `X ×_{A,[p^n]} A` and its points `(x, u)`). Let
`χ : C_{n,k} → X_k ×_{J,[p^n]} J` lie over `X_k`, let `t ∈ J_X[p^n](K̄)` have image `t'` in
`J_{X_k}[p^n](Ω)` along `e : K̄ → Ω`, and let `σ'` be an automorphism of `(C_{n,k})_Ω` lying over
`τ_n(t)` (`SmoothProjCurve.exists_aut_baseChange`). Then `χ_Ω ∘ σ' = [t'] ∘ χ_Ω`, where `[t']` is
the translation `(x, u) ↦ (x, u + t')` (`LocalCover.translateT`).

Why it is true: both sides lie over `X_Ω`, since `τ_n(t)` lies over `X_{K̄}` (`CoverTower.τ_π`)
and the translations over `X` (`LocalCover.translateT_toCurve`). On the `J`-coordinates, the map
`u ∘ χ_Ω` and the base change of `φ_n : C_{n,K̄} → J_X` have `p^n`-th multiples `AJ_z ∘ π_n` and
`AJ_{x₀} ∘ π_n` (`CoverTower.φ_pow`, the pullback square of the cover), which differ by a
constant (`abelJacobi_translate`). So their quotient is a map from the connected curve
`(C_{n,k})_Ω` into a fibre of the étale separated map `[p^n]`, hence constant (rigidity,
`ext_of_formallyUnramified`; SGA 1, Exp. I, Cor. 5.4). As `φ_n ∘ τ_n(t) = φ_n + t`
(`CoverTower.τ_φ`), `u ∘ χ_Ω ∘ σ' = u ∘ χ_Ω + t'`, which is the `J`-coordinate of `[t'] ∘ χ_Ω`
(`LocalCover.translateBy_toJac`). Maps into the cover agree when both coordinates agree
(`LocalCover.hom_ext`).

Proof: from `CoverTower.map_comp_projΩ_π`, `CoverTower.map_comp_eq_mul_pointMorph` and
`LocalCover.hom_ext`. -/
theorem CoverTower.deck_baseChange_comp_eq_translateT [CharZero k] [IsAlgClosed Ω]
    (e : k̄ K →ₐ[K] Ω) (n : ℕ) {z : (𝒞.X.baseChangeCurve k).Point k}
    (χ : ((𝒞.C n).baseChangeCurve k).toOver ⟶ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (hχ : χ ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    (t : 𝒞.Deck n) (t' : Torsion (𝒞.𝒥X.baseChange k) Ω (p ^ n))
    (ht : (t' : (ofTC (𝒞.𝒥X.baseChange k).J).Point Ω) = AV.toBaseChange (k := k) (ofTC 𝒞.𝒥X.J)
      ((ofTC 𝒞.𝒥X.J).map e ((Multiplicative.toAdd t : TateModuleLevel p
        ((ofTC 𝒞.𝒥X.J).Point (k̄ K)) n) : (ofTC 𝒞.𝒥X.J).Point (k̄ K))))
    (σ' : Aut (((𝒞.C n).baseChangeCurve k).baseChange Ω))
    (hσ : σ'.hom.left ≫ (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e =
      (SmoothProjCurve.curveTowerIso k Ω (𝒞.C n)).hom.left ≫
        SmoothProjCurve.baseChangeProj (𝒞.C n).toOver e ≫ (𝒞.τ n t).hom.left) :
    σ'.hom ≫ (baseChangeOver k Ω).map χ =
      (baseChangeOver k Ω).map χ ≫ translateT (𝒞.𝒥X.baseChange k) z t' := by
  have hχ' : χ ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) =
      (baseChangeOver K k).map (𝒞.π n) ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hχ]
  apply hom_ext_projΩ
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, map_baseChange_projΩ,
    map_translateΩ_fstΩ, comp_translateBy]
  refine LocalCover.hom_ext (𝒞.𝒥X.baseChange k) z ?_ ?_
  · rw [translateBy_toCurve]
    simp only [Category.assoc]
    rw [map_baseChange_projΩ_assoc, hχ', 𝒞.map_comp_projΩ_π_assoc e n t σ' hσ]
  · rw [translateBy_toJac]
    simp only [Category.assoc]
    rw [map_baseChange_projΩ_assoc, map_baseChange_projSpecΩ_assoc]
    refine 𝒞.map_comp_eq_mul_pointMorph e n (z := z) _ ?_ t t' ht σ' hσ
    rw [← comp_mulMap, Category.assoc, Category.assoc, ← toCurve_abelEmbedding,
      reassoc_of% hχ']

end SectionConjecture
