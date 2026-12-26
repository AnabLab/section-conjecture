import SectionConjecture.PartI.KummerDeck
import SectionConjecture.PartI.KummerGraphNorm
import SectionConjecture.PartI.KummerDeckLocal
import SectionConjecture.PartI.KummerGaloisLocal
import SectionConjecture.PartI.KummerPushPull
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.TateFormAlgClosed

/-!
# The geometry of the local Kummer pairs

Ingredients of `exists_localKummerGraph_geom` (`KummerGraphLocal.lean`; draft §5, splitglobal.tex
l.174–183; splitlocal.tex l.21–74). There `θ : T = Δ^ab ≅ T_pJ_{X_k}(Ω)` is `θT : Δ^ab ≅ T_pJ_X`,
normalised by the deck action (`CoverTower.exists_isDeckLevel`), followed by
`T_pJ_X(K̄) ≅ T_pJ_{X_k}(Ω)` along `ι_K : K̄ → k̄` and an embedding `j : k̄ → Ω`; and
`φ_n : C_{n,k} ≅ C_n` is any isomorphism over `X_k`.

* `isImageStable_of_equivariant`: the preimage of a stable subset under an equivariant
  `θ : Δ^ab ≅ A` is stable under the image of `G`.
* `CoverTower.localTate`: the comparison `T_pJ_X(K̄) ≅ T_pJ_{X_k}(Ω)`,
  `CoverTower.galoisTate_localTate`: it intertwines the Galois actions, and
  `CoverTower.coe_proj_localTate`: on `p^n`-torsion it is the map along `j ∘ ι_K`.
* `CoverTower.map_tateAction_of_isDeckLevel`: `θT` is `G_K`-equivariant, from
  `CoverTower.IsDeckLevel.apply_levelAut`; `CoverTower.exists_galoisTate_localTate`: so the local
  `θ` is `G_k`-equivariant.
* `LocalCover.baseChangeCoverIso`: the local cover of `X_k` at a point is that of `X`, and
  `CoverTower.exists_iso_localCover`: `C_{n,k}` is the local cover `X_k ×_{J,[p^n]} J` at `z`, over
  `X_k`, from `CoverTower.existsUnique_localCoverIso`.
* `IsLocalKummerPair.galois`: local Kummer pairs along a `G_k`-equivariant `g` are stable under
  `Π_v`.
* `CoverTower.exists_localKummer_autAction_eq_deckTate`: under `φ` and `π_n`, the deck
  transformations `τ_n(t)` of `C_{n,K̄}` become the deck transformations `[t]` of `Z_n`, with the
  ingredients of `KummerDeckLocal.lean`.
* `CoverTower.map_abelSum_sum_transport_eq_pointHom` and `IsLocalKummerPair.pushPull`: `N_W` acts
  on local Kummer pairs through the deck transformations `[p^{b-1} w]` of `Z_n`, with the
  ingredients of `KummerPushPull.lean`.

Stated with `sorry`:
* `CoverTower.abelSum_divisorRestrict_zQuotient`: along any `φ_n` over `X_k`, the map
  `g : J_n(K̄) → J'_n(k̄)` is the norm to `B_H` followed by `Pic⁰(B_H) → J'_n(k̄)`, injective and
  onto on torsion, as `B_H ⊗_{K̄} k̄` is the function field of `Z_{n,k̄}`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Stable

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {G : Type} [Group G]
  {ρ : G →* ContinuousOut D}

/-- **Preimages under an equivariant map are stable**: if `θ : Δ^ab ≅ A` turns the action of each
`g ∈ G` on `Δ^ab` into a map of `A` that preserves `S`, then `θ⁻¹(S)` is stable under the image of
`G` in `Aut(Δ^ab)`. -/
theorem isImageStable_of_equivariant {A : Type} [AddCommGroup A]
    (θ : Additive (TopologicalAbelianization D) ≃+ A) {S : Set A}
    (hθ : ∀ g : G, ∃ e : A → A, (∀ a ∈ S, e a ∈ S) ∧
      ∀ t, θ (Additive.ofMul (tateAction ρ g t)) = e (θ (Additive.ofMul t)))
    {M : Subgroup (TopologicalAbelianization D)} (hM : ∀ t, t ∈ M ↔ θ (Additive.ofMul t) ∈ S) :
    IsImageStable ρ M := by
  rintro ⟨_, g, rfl⟩ t ht
  obtain ⟨e, heS, he⟩ := hθ g
  rw [hM] at ht ⊢
  change θ (Additive.ofMul (tateAction ρ g t)) ∈ S
  rw [he]
  exact heS _ ht

end Stable

section LocalTate

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {k : Type} [Field k] [CharZero k] [Algebra K k] {Ω : Type} [Field Ω] [Algebra k Ω]

/-- **The comparison `T_pJ_X(K̄) ≅ T_pJ_{X_k}(Ω)`** (draft §5, splitglobal.tex l.174–183) along
`ι_K : K̄ → k̄` and an embedding `j : k̄ → Ω` over `k`:
`T_pJ_X(K̄) → T_pJ_X(k̄) = T_pJ_{X_k}(k̄) → T_pJ_{X_k}(Ω)`. The outer maps are bijective, since
torsion points of an abelian variety do not change under extension of algebraically closed fields
of characteristic zero (`Standard.tateMapEquiv`). -/
def CoverTower.localTate (ιK : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) :
    𝒞.T ≃+ tate (𝒞.𝒥X.baseChange k) Ω p :=
  ((Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p ιK).toAddEquiv.trans
    (Standard.tateCongr p
      (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm).toAddEquiv).trans
    (Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j).toAddEquiv

/-- **`localTate` is Galois equivariant**: for `τ ∈ Aut(K̄/K)`, `g ∈ Aut(k̄/k)` and
`σ ∈ Aut(Ω/k)` with `ι_K ∘ τ = g ∘ ι_K` and `σ ∘ j = j ∘ g`, it turns the action of `τ` on
`T_pJ_X(K̄)` into that of `σ` on `T_pJ_{X_k}(Ω)` (`AV.baseChangePointEquiv_map`). -/
theorem CoverTower.galoisTate_localTate (ιK : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω)
    {τ : k̄ K ≃ₐ[K] k̄ K} {g : k̄ k ≃ₐ[k] k̄ k} {σ : Ω ≃ₐ[k] Ω}
    (hτ : ιK.comp τ.toAlgHom = (g.toAlgHom.restrictScalars K).comp ιK)
    (hσ : ∀ x, σ (j x) = j (g x)) (x : 𝒞.T) :
    galoisTate (𝒞.𝒥X.baseChange k) p σ (𝒞.localTate ιK j x) =
      𝒞.localTate ιK j (TateModule.map ((ofTC 𝒞.𝒥X.J).map τ.toAlgHom) x) := by
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  change ((ofTC 𝒞.𝒥X.J).baseChange k).map (σ : Ω →ₐ[k] Ω)
      (((ofTC 𝒞.𝒥X.J).baseChange k).map j
        ((AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
          ((ofTC 𝒞.𝒥X.J).map ιK (TateModule.proj n x : (ofTC 𝒞.𝒥X.J).Point (k̄ K))))) =
    ((ofTC 𝒞.𝒥X.J).baseChange k).map j
      ((AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
        ((ofTC 𝒞.𝒥X.J).map ιK ((ofTC 𝒞.𝒥X.J).map τ.toAlgHom
          (TateModule.proj n x : (ofTC 𝒞.𝒥X.J).Point (k̄ K)))))
  rw [← SAV.AbVar.map_comp, show (σ : Ω →ₐ[k] Ω).comp j = j.comp g.toAlgHom from AlgHom.ext hσ,
    SAV.AbVar.map_comp, ← (ofTC 𝒞.𝒥X.J).map_comp ιK τ.toAlgHom, hτ, SAV.AbVar.map_comp]
  congr 1
  rw [AddEquiv.eq_symm_apply, AV.baseChangePointEquiv_map, AddEquiv.apply_symm_apply]

/-- **`localTate` on torsion points**: when `Ω` is also a `K`-algebra, through `k`, the image of
`x mod p^n` under `localTate` in `J_{X_k}[p^n](Ω)` is that of `x mod p^n ∈ J_X[p^n](K̄)` along
`j ∘ ι_K` (`AV.toBaseChange`). -/
theorem CoverTower.coe_proj_localTate [Algebra K Ω] [IsScalarTower K k Ω]
    (ιK : k̄ K →ₐ[K] k̄ k) (j : k̄ k →ₐ[k] Ω) (x : 𝒞.T) (n : ℕ) :
    ((TateModule.proj n (𝒞.localTate ιK j x) : TateModuleLevel p
      ((ofTC (𝒞.𝒥X.baseChange k).J).Point Ω) n) : (ofTC (𝒞.𝒥X.baseChange k).J).Point Ω) =
      AV.toBaseChange (k := k) (ofTC 𝒞.𝒥X.J) ((ofTC 𝒞.𝒥X.J).map ((j.restrictScalars K).comp ιK)
        (TateModule.proj n x : (ofTC 𝒞.𝒥X.J).Point (k̄ K))) := by
  have h := (AddEquiv.symm_apply_eq (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k))).mpr
    (AV.baseChangePointEquiv_toBaseChange (k := k) (ofTC 𝒞.𝒥X.J)
      ((ofTC 𝒞.𝒥X.J).map ιK (TateModule.proj n x : (ofTC 𝒞.𝒥X.J).Point (k̄ K)))).symm
  change ((ofTC 𝒞.𝒥X.J).baseChange k).map j
      ((AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
        ((ofTC 𝒞.𝒥X.J).map ιK (TateModule.proj n x : (ofTC 𝒞.𝒥X.J).Point (k̄ K)))) = _
  rw [h, AV.map_toBaseChange, ← SAV.AbVar.map_comp]

end LocalTate

section Equivariant

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

include s in
/-- **`θT` is `G_K`-equivariant** (draft §5, splitglobal.tex l.151–152): if its reductions `θ_n`
are the deck action of `Δ/Δ_n` (`CoverTower.IsDeckLevel`), then `θT(g t) = ι g ι⁻¹ (θT t)` for
`g ∈ G_K` acting on `T` through `π` and `ρ`, by `CoverTower.IsDeckLevel.apply_levelAut` for
`y = f(g)` at every level. -/
theorem CoverTower.map_tateAction_of_isDeckLevel (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    {ι : Kbar K F ≃ₐ[K] k̄ K}
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) (g : GK K F)
    (t : TopologicalAbelianization (GeomProP K F p)) :
    θT (Additive.ofMul (tateAction ρ (π g) t)) =
      TateModule.map ((ofTC 𝒞.𝒥X.J).map (ι.autCongr g).toAlgHom) (θT (Additive.ofMul t)) := by
  refine TateModule.ext fun n ↦ ?_
  have h := (hθ n).apply_levelAut s hF hcont hres hab π hπ (f g)
    (t : TLevel (GeomProP K F p) (p ^ n))
  rw [levelAut_mk, toGammaHom_right, proj_toDescended, MonoidHom.comp_apply, hres] at h
  rw [hθT, hθT] at h
  exact Multiplicative.ofAdd.injective h

include s in
/-- **The local `θ` is `G_k`-equivariant** (draft §5, splitglobal.tex l.174–183): for `g ∈ G_k`
and `σ ∈ Aut(Ω/k)` extending `g` along `j` (`Standard.exists_algEquiv_comp_eq_of_isAlgebraic`),
`localTate ∘ θT` turns the action of `g` on `T` through `ι_G` into that of `σ`
(`CoverTower.map_tateAction_of_isDeckLevel`, `CoverTower.galoisTate_localTate` and
`Standard.decompHom_spec`). -/
theorem CoverTower.exists_galoisTate_localTate (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    {ι : Kbar K F ≃ₐ[K] k̄ K}
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) {ιG : Field.absoluteGaloisGroup k →* G}
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (j : k̄ k →ₐ[k] Ω) (g : Field.absoluteGaloisGroup k) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ t : TopologicalAbelianization (GeomProP K F p),
      𝒞.localTate (ιv.comp ι.symm.toAlgHom) j
          (θT (Additive.ofMul (tateAction (ρ.comp ιG) g t))) =
        galoisTate (𝒞.𝒥X.baseChange k) p σ
          (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t))) := by
  obtain ⟨σ, hσ⟩ := Standard.exists_algEquiv_comp_eq_of_isAlgebraic j (j.comp g.toAlgHom)
  refine ⟨σ, fun t ↦ ?_⟩
  subst hιG
  have hτ : (ιv.comp ι.symm.toAlgHom).comp (ι.autCongr (Standard.decompHom ιv g)).toAlgHom =
      (g.toAlgHom.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom) := AlgHom.ext fun x ↦ by
    simp [AlgEquiv.autCongr_apply, Standard.decompHom_spec]
    rfl
  rw [𝒞.galoisTate_localTate _ j hτ hσ]
  exact congrArg _ (𝒞.map_tateAction_of_isDeckLevel s hF hcont hres hab π hπ hθT hθ _ t)

end Equivariant

section BaseChangeCover

open Limits TauCeti.AlgebraicGeometry

namespace LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k]

/-- `(J_k)_k ≅ J_k`, between the Jacobians where the two Abel embeddings land. -/
private abbrev jacTowerIso : (jac (𝒥.baseChange k) k).toOver ≅ (jac 𝒥 k).toOver :=
  avTowerOver k k 𝒥.J

/-- The Abel embedding of `𝒥.baseChange k` at `z` is that of `𝒥` at the image of `z` in `X_k`
(`AbelJacobiSystem.baseChange_abelJacobi`). -/
private theorem abelEmbedding_baseChange_comm (z : (X.baseChangeCurve k).Point k) :
    abelEmbedding (𝒥.baseChange k) z ≫ (jacTowerIso 𝒥).hom =
      (curveSelfIso (X := X.baseChangeCurve k)).hom ≫
        abelEmbedding 𝒥 (z ≫ (curveSelfIso (X := X.baseChangeCurve k)).hom) := by
  change (𝒥.baseChange k).abelJacobi k z ≫ _ = _
  rw [SmoothProjCurve.AbelJacobiSystem.baseChange_abelJacobi]
  change ((towerIso k k X.toOver).hom ≫ 𝒥.abelJacobi k (z ≫ (towerIso k k X.toOver).hom) ≫
    AbelianVariety.Hom.toOverHom (avTowerIso k k 𝒥.J).inv) ≫ (avTowerOver k k 𝒥.J).hom = _
  rw [toOverHom_avTowerIso_inv, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    SplitPieces.towerIso_self]
  rfl

/-- `(J_k)_k ≅ J_k` commutes with multiplication by `N`, as a homomorphism of abelian
varieties. -/
private theorem mulMap_baseChange_comm (N : ℕ) :
    mulMap (𝒥.baseChange k) k N ≫ (jacTowerIso 𝒥).hom = (jacTowerIso 𝒥).hom ≫ mulMap 𝒥 k N := by
  change _ ≫ (avTowerOver k k 𝒥.J).hom = (avTowerOver k k 𝒥.J).hom ≫ _
  rw [← toOverHom_avTowerIso_hom]
  exact ((AbelianVariety.Hom.toOverHom_comp _ _).symm.trans
    (congrArg AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy_comp _ _))).trans
    (AbelianVariety.Hom.toOverHom_comp _ _)

/-- **The local cover of `X_k` at `z` is the local cover of `X` at `z`** (draft §2, intnorms.tex
l.10): the fibre product `X_k ×_{J_k,[N]} J_k` of `𝒥.baseChange k` at a `k`-point `z` of `X_k` is
that of `𝒥` at the image of `z` in `X(k)`, along `(X_k)_k ≅ X_k` and `(J_k)_k ≅ J_k`. -/
def baseChangeCoverIso (z : (X.baseChangeCurve k).Point k) (N : ℕ) :
    cover (𝒥.baseChange k) z N ≅ cover 𝒥 (z ≫ (curveSelfIso (X := X.baseChangeCurve k)).hom) N :=
  @asIso _ _ _ _ (pullback.map _ _ _ _ (curveSelfIso (X := X.baseChangeCurve k)).hom
    (jacTowerIso 𝒥).hom (jacTowerIso 𝒥).hom (abelEmbedding_baseChange_comm 𝒥 z)
    (mulMap_baseChange_comm 𝒥 N)) (pullback.map_isIso _ _ _ _ _ _ _ _ _)

/-- `baseChangeCoverIso` lies over `(X_k)_k ≅ X_k`. -/
@[reassoc]
theorem baseChangeCoverIso_hom_toCurve (z : (X.baseChangeCurve k).Point k) (N : ℕ) :
    (baseChangeCoverIso 𝒥 z N).hom ≫
        toCurve 𝒥 (z ≫ (curveSelfIso (X := X.baseChangeCurve k)).hom) N =
      toCurve (𝒥.baseChange k) z N ≫ (curveSelfIso (X := X.baseChangeCurve k)).hom :=
  pullback.lift_fst _ _ _

end LocalCover

end BaseChangeCover

section Cover

open Limits

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **`C_{n,k}` is the local cover at `z`** (draft §5, splitglobal.tex l.15–20): if `z ∈ X_k(k)`
lifts to `C_{n,k}(k)`, there is an isomorphism `C_{n,k} ≅ X_k ×_{J,[p^n]} J` over `X_k`, where the
right side is the local cover of `X_k` at `z` (`LocalCover.cover`, draft §2, intnorms.tex l.10).
This is `CoverTower.existsUnique_localCoverIso` at the points `Spec k → X` and `Spec k → C_n` under
`z` and its lift, read on `LocalCover.baseChangeCoverIso`. -/
theorem CoverTower.exists_iso_localCover (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    {k : Type} [Field k] [Algebra K k] {z : (𝒞.X.baseChangeCurve k).Point k} {n : ℕ}
    (hz : ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z) :
    ∃ ψ : ((𝒞.C n).baseChangeCurve k).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n),
      ψ.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
          (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom =
        (baseChangeOver K k).map (𝒞.π n) := by
  obtain ⟨z', hz'⟩ := hz
  let z₀ : SAV.spec K k ⟶ 𝒞.X.toOver :=
    Over.homMk ((z ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom).left ≫
      bcFst k 𝒞.X.toOver) (by
        rw [Category.assoc, bcFst_hom, ← Category.assoc, Over.w]
        exact Category.id_comp _)
  let z₀' : SAV.spec K k ⟶ (𝒞.C n).toOver :=
    Over.homMk ((z' ≫ (curveSelfIso (X := (𝒞.C n).baseChangeCurve k)).hom).left ≫
      bcFst k (𝒞.C n).toOver) (by
        rw [Category.assoc, bcFst_hom, ← Category.assoc, Over.w]
        exact Category.id_comp _)
  have hz₀ : z₀' ≫ 𝒞.π n = z₀ := by
    apply Over.OverMorphism.ext
    change ((z' ≫ (curveSelfIso (X := (𝒞.C n).baseChangeCurve k)).hom).left ≫
      bcFst k (𝒞.C n).toOver) ≫ (𝒞.π n).left =
      (z ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom).left ≫ bcFst k 𝒞.X.toOver
    rw [Category.assoc, ← bcFst_map, ← hz']
    simp only [Over.comp_left, Category.assoc]
    congr 1
    exact (bcFst_map_assoc (K := k) (L := k) ((baseChangeOver K k).map (𝒞.π n)) _).symm
  have hspec : specPoint z₀ = z ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans
        (Over.w (z ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom)).symm
  obtain ⟨e, ⟨he, -⟩, -⟩ := 𝒞.existsUnique_localCoverIso (k := k) hF hcont hres hab hz₀
  have key : ∀ y : 𝒞.X.Point k, z ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = y →
      ∀ N : ℕ, p ^ n = N → ∃ c : cover 𝒞.𝒥X y N ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n),
        c.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
          (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = toCurve 𝒞.𝒥X y N := by
    rintro _ rfl _ rfl
    exact ⟨(baseChangeCoverIso 𝒞.𝒥X z (p ^ n)).symm, by
      rw [Iso.symm_hom, Iso.inv_comp_eq, baseChangeCoverIso_hom_toCurve]⟩
  obtain ⟨c, hc⟩ := key _ hspec.symm _ (one_mul _).symm
  exact ⟨e ≪≫ c, by rw [Iso.trans_hom, Category.assoc, hc, he]⟩

end Cover

section Geometry

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

/-- **Under `θ` and `φ_n`, `B_H ⊗_{K̄} k̄` is the function field of `Z_{n,k̄}`** (draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.21–60). Let `θT : Δ^ab ≅ T_pJ_X` be normalised by the
deck action (`CoverTower.IsDeckLevel`), let `L = θ⁻¹(L')` for `θ = localTate ∘ θT` and the
connected part `L' ⊆ T_pJ_{X_k}(Ω)`, and let `φ : C_{n,k} ≅ C_n` be an isomorphism over `X_k`.
Then the map `g : J_n(K̄) → J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄) → J'_n(k̄)` along `ι_K = ι_v ∘ ι⁻¹`,
`φ` and `π_n : C_n → Z_n` (`localKummerMap`) is the norm `N` of divisors to the field `B_H` of the
local level `H` (`divisorRestrict`) followed by `Pic⁰(B_H) → Pic⁰(Z_{n,k̄}) = J'_n(k̄)`:
* `g(ι(Σ D)) = 0` when `N(D)` is principal;
* if `N(D)` is torsion and `g(ι(Σ D)) = 0`, then `N(D)` is principal;
* every `x ∈ J'_n[p^m](k̄)` is `g(ι(Σ D))` for some `D` with `p^m N(D)` principal.

Proof sketch. Through `θ_n` and `ι_K`, the deck transformations `τ_n(t)` of `C_{n,k̄}`
(`CoverTower.IsDeckLevel`) are the translations of the local cover by `J[p^n]`: the map
`(π_n, φ_n − φ_n(z'))` of `CoverTower.existsUnique_localCoverIso` intertwines them. This does not
depend on `φ`, since two isomorphisms over `X_k` differ by a deck transformation and the deck group
is abelian. So `Δ_H/Δ_n` (`geomStab`), which `θ` maps onto `(p^b L' + p^n T)/p^n T`, is the group
`A` with `Z_{n,k̄} = C_{n,k̄}/A` (splitlocal.tex l.52–60), and `ι_K` extends to
`B_H ⊗_{K̄} k̄ ≅ k̄(Z_n)` over the inclusion `B_H ⊆ K̄ · F_n` and `π_n ∘ φ`. Then `N` is the
pushforward of divisors along `π_n`, which on `Pic⁰` is the Jacobian norm
(`AbelJacobiSystem.pushforward`). `Pic⁰(B_H) → J'_n(k̄)` is injective, and bijective on torsion,
since torsion points of an abelian variety do not change under extension of algebraically closed
fields of characteristic zero; and `N` is onto, since every place of `B_H` lies under a place of
`K̄ · F_n`.

This needs further decomposition. -/
theorem CoverTower.abelSum_divisorRestrict_zQuotient (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (ι : Kbar K F ≃ₐ[K] k̄ K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔ 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t)) ∈
      connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n)) :
    (∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
      (c : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
      divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c →
      AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
          (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
            (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
              ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map
                ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D))))) = 0) ∧
    (∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (i : ℕ)
      (a : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
      ((p ^ i : ℕ) : ℤ) •
          divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a →
      AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
          (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
            (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
              ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map
                ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D))))) = 0 →
      ∃ c : (levelCoverField f p n
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ,
        divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
          TauCeti.Divisor.principal (isFunctionField_levelCoverField
            (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c) ∧
    (∀ (m : ℕ) (x : TateModuleLevel p ((ofTC 𝒥Z.J).Point (k̄ k)) m),
      ∃ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
        (a : (levelCoverField f p n
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
        ((p ^ m : ℕ) : ℤ) •
            divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))
              D =
          TauCeti.Divisor.principal (isFunctionField_levelCoverField
            (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a ∧
        AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
            (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
              (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
                ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map
                  ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D))))) =
          (x : (ofTC 𝒥Z.J).Point (k̄ k))) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  set U := geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)
  have hB := isFunctionField_levelCoverField U (hE n)
  have hC := isFunctionField_coverGeomField (hE n)
  set g := 𝒞.zQuotientHom ι ιv qZ 𝒥Z isoC 𝒥C φ with hg_def
  -- the values `α` on the places of `B_H`, through a place of `K̄ · F_n` above each one
  choose lift hlift using TauCeti.Place.restrict_surjective (k := Kbar K F) (k' := Kbar K F)
    (F := levelCoverField f p n U) (F' := coverGeomField f p n) hC
  let α : TauCeti.Place (Kbar K F) (levelCoverField f p n U) → (ofTC 𝒥Z.J).Point (k̄ k) :=
    fun P ↦ g (coverAbel 𝒞 ι hE n (lift P))
  have hα : ∀ R : TauCeti.Place (Kbar K F) (coverGeomField f p n),
      α (R.restrict (Kbar K F) (levelCoverField f p n U)) = g (coverAbel 𝒞 ι hE n R) :=
    fun R ↦ 𝒞.zQuotientHom_coverAbel_eq_of_restrict_eq s hF hg hcont hres hab ι hE hθT hθ ιv ιG
      hιc 𝒢 hV j hLθ hL b n qZ 𝒥Z isoC 𝒥C φ hφ _ R (hlift _)
  have hiff := 𝒞.abelSum_eq_zero_iff_of_zQuotientHom s hF hg hcont hres hab ι hE hθT hθ ιv ιG
    hιc 𝒢 hV j hLθ hL b n qZ 𝒥Z isoC 𝒥C φ hφ α hα
  -- `Σ_α N(D) = g(ι(Σ D))`, and `N` preserves degrees
  have hN : ∀ D, AbelKummer.abelSum α (divisorRestrict f p n U D) =
      g (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D) := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp only [divisorRestrict, Finsupp.mapDomain_zero, map_zero]
    | add D E hD hE' =>
      rw [divisorRestrict, Finsupp.mapDomain_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hD hE'
    | single R m =>
      rw [divisorRestrict, Finsupp.mapDomain_single, AbelKummer.abelSum_single,
        AbelKummer.abelSum_single, hα, map_zsmul]
  have hdeg : ∀ D, TauCeti.Divisor.degree (divisorRestrict f p n U D) =
      TauCeti.Divisor.degree D := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp only [divisorRestrict, Finsupp.mapDomain_zero, map_zero]
    | add D E hD hE' =>
      rw [divisorRestrict, Finsupp.mapDomain_add, map_add, map_add]
      exact congrArg₂ (· + ·) hD hE'
    | single R m =>
      rw [divisorRestrict, Finsupp.mapDomain_single, TauCeti.Divisor.degree_single,
        TauCeti.Divisor.degree_single, R.degree_eq_one_of_isAlgClosed_of_isFunctionField hC,
        (R.restrict (Kbar K F) _).degree_eq_one_of_isAlgClosed_of_isFunctionField hB]
  have hpow : ∀ i : ℕ, ((p ^ i : ℕ) : ℤ) ≠ 0 := fun i ↦
    Int.natCast_ne_zero.mpr (pow_ne_zero i (Fact.out : p.Prime).ne_zero)
  refine ⟨fun D c hc ↦ ?_, fun D i a ha h0 ↦ ?_, fun m x ↦ ?_⟩
  · have h := (hiff _ (by rw [hc]; exact TauCeti.Divisor.degree_principal _ _)).mpr ⟨c, hc⟩
    rw [hN] at h
    exact h
  · have h0' : TauCeti.Divisor.degree (divisorRestrict f p n U D) = 0 := by
      have h := congrArg TauCeti.Divisor.degree ha
      rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (hpow i)
    exact (hiff _ h0').mp ((hN D).trans h0)
  · obtain ⟨y, hy⟩ := 𝒞.exists_zQuotientHom_eq_of_torsion ι ιv 𝒢 hV b n qZ 𝒥Z isoC 𝒥C φ m x
    have := isFractionRing_coverGeomField (hE n)
    obtain ⟨D, hD0, hDy⟩ := ((𝒞.𝒥 n).toJacobianData.abel_jacobi (𝒞.ηC n) (𝒞.flat_ηC n)
      (𝒞.mono_ηC n) hC (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))).2.2 y
    have hDy' : AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D = y := hDy
    have hx : ((p ^ m : ℕ) : ℤ) • (x : (ofTC 𝒥Z.J).Point (k̄ k)) = 0 :=
      (Submodule.mem_torsionBy_iff _ _).mp x.2
    obtain ⟨a, ha⟩ := (hiff (((p ^ m : ℕ) : ℤ) • divisorRestrict f p n U D)
      (by rw [map_zsmul, hdeg, hD0, smul_zero])).mp
      (by rw [map_zsmul, hN, hDy', hy, hx])
    exact ⟨D, a, ha, (congrArg g hDy').trans hy⟩

variable (χ : G →* ℤ_[p]ˣ)

/-- **Local Kummer pairs are natural for `Π_v`** (draft §5, splitglobal.tex l.174–183: "The same
local calculation applies to `Z_n`"; the local form of `IsGlobalKummerPair.galois_section`). Let
`g : J_n(K̄) → A(k̄)` be `G_k`-equivariant, where `σ ∈ G_k` acts on `J_n(K̄)` through
`ι ∘ decompHom ι_v σ ∘ ι⁻¹`. If `x` is a partner of `u` along `g` (`IsLocalKummerPair`), then for
`y ∈ Π_v = OuterPullback (ρ ∘ ι_G)` with image `σ ∈ G_k`, `σ x` is a partner of `y • u`.

Proof sketch. Let `γ ∈ Gal(Ω/F)` lift `f(decompHom ι_v σ)`. Its image in `Π_v` has the image `σ`
in `G_k`, so it differs from `y` by an element of `incl Δ`, which acts trivially on `V(H, m)`, and
it maps into `H` (by `hs`). So `γ` preserves `K̄ · F_n` (it fixes `F_n`) and `B_H`
(`conj_mem_geomPreimage`), and a witness `(a, D)` of `(u, x)` gives the witness `(γ a, γ D)` of
`(y • u, σ x)`: `Σ γ D = γ(Σ D)` (`abelSum_coverAbel_transport`), so `g(ι(Σ γ D)) = σ(g(ι(Σ D)))`
by the equivariance of `g`, and `γ a` has the Kummer character `ζ_m^{Sh(y • u)}` as in
`HasShapiroKummer.map`, since `γ ζ_m = ζ_m^{χ(ι_G σ)}` by `hcyc`.

This needs further decomposition. -/
theorem IsLocalKummerPair.galois (hres : ∀ g, pi1Res K F (f g) = g)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {k : Type} [Field k] [CharZero k]
    [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hL : IsImageStable (ρ.comp ιG) L) (b : ℕ) (ζ : ℕ → Ω F) {n m : ℕ} (hζ : ζ m ^ p ^ m = 1)
    [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
    (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))
    {A : SAV.AbVar k} (g : (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ A.Point (k̄ k))
    (hg : ∀ (σ : Field.absoluteGaloisGroup k) (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)),
      g ((ofTC (𝒞.𝒥 n).J).map (ι.autCongr (Standard.decompHom ιv σ)).toAlgHom P) =
        A.map σ.toAlgHom (g P))
    (y : OuterPullback (ρ.comp ιG))
    {u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V}
    {x : TateModuleLevel p (A.Point (k̄ k)) m}
    (h : IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x) :
    IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g
      ((QuotientGroup.mk y : OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG)) • u)
      (TateModule.levelMap (A.map (OuterPullback.proj (ρ.comp ιG) y).toAlgHom) m x) := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  set σ := OuterPullback.proj (ρ.comp ιG) y
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F)
    (f (Standard.decompHom ιv σ))
  have hγ' : (γ : Pi1 K F) = f (Standard.decompHom ιv σ) := hγ
  have hgγ : res K F γ = Standard.decompHom ιv σ := (congrArg (pi1Res K F) hγ').trans (hres _)
  have hx₀ : OuterPullback.proj ρ (toDescended ρ (π.comp (pi1Res K F)) hπ (γ : Pi1 K F)) =
      ιG σ := by
    rw [proj_toDescended, MonoidHom.comp_apply,
      show pi1Res K F (γ : Pi1 K F) = res K F γ from rfl, hgγ, hιG]
    rfl
  -- `y₀ ∈ Π_v`: the image of `γ` in `Π`, over `σ ∈ G_k`
  let y₀ : OuterPullback (ρ.comp ιG) :=
    ⟨(OuterPullback.act ρ (toDescended ρ (π.comp (pi1Res K F)) hπ (γ : Pi1 K F)), σ),
      (OuterPullback.mk_act ρ _).trans (congrArg ρ hx₀)⟩
  have hy₀ : OuterPullback.act (ρ.comp ιG) y₀ = conjAut K F p (γ : Pi1 K F) := rfl
  have hmk : (QuotientGroup.mk y : OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG)) =
      QuotientGroup.mk y₀ := by
    refine QuotientGroup.eq.mpr ?_
    rw [geomKernel, ← OuterPullback.ker_proj, MonoidHom.mem_ker, map_mul, map_inv]
    exact inv_mul_cancel σ
  have hy₀H : AbelianSplitting.toGammaHom (ρ.comp ιG) (s.comap ιG hιc) y₀ ∈
      localLevel (ρ.comp ιG) p hL b n := by
    have hleft : (s.toHom (OuterPullback.comap ρ ιG y₀)).left = 1 := by
      rw [show OuterPullback.comap ρ ιG y₀ =
          toDescended ρ (π.comp (pi1Res K F)) hπ (γ : Pi1 K F) from
        OuterPullback.ext ρ rfl hx₀.symm, hγ', hs]
      rfl
    have hinr : (s.comap ιG hιc).toHom y₀ = SemidirectProduct.inr σ :=
      SemidirectProduct.ext hleft rfl
    change toGamma (ρ.comp ιG) ((s.comap ιG hιc).toHom y₀) ∈ _
    rw [hinr]
    exact gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n _)
  have hfix (z : Ω F) (hz : z ∈ coverField f p n) : γ z = z :=
    apply_eq_of_mem_coverSubgroup (hγ' ▸ mem_coverSubgroup f p n _) hz
  have hU : ∀ τ ∈ geomPreimage K F p
      (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)),
      γ⁻¹ * τ * γ ∈ geomPreimage K F p
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) :=
    fun τ hτ ↦ conj_mem_geomPreimage_of_act hy₀ hy₀H hτ
  have hU' : ∀ τ ∈ geomPreimage K F p
      (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)),
      γ * τ * γ⁻¹ ∈ geomPreimage K F p
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) := by
    intro τ hτ
    have h := conj_mem_geomPreimage_of_act (γ := γ⁻¹) (y := y₀⁻¹)
      (by rw [map_inv, hy₀, QuotientGroup.mk_inv, map_inv])
      (by rw [map_inv]; exact inv_mem hy₀H) hτ
    rwa [inv_inv] at h
  have := isFractionRing_coverGeomField (hE n)
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  let τB := levelCoverFieldConj _ (hE n) γ hU hU' hfix
  refine ⟨Units.map (τB : _ →* _) a,
    AbelKummer.transport (res K F γ).toRingEquiv (ConstantExtension.extendConstants
      (E := coverField f p n) (L := coverGeomField f p n) (res K F γ))
      (ConstantExtension.extendConstants_algebraMap_const _) D, ?_, ?_, ?_⟩
  · rw [divisorRestrict_transport (hE n) γ hU hU' hfix, ← map_zsmul, hD₁,
      AbelKummer.transport_principal]
  · have hdeg : TauCeti.Divisor.degree D = 0 := by
      have h1 := congrArg TauCeti.Divisor.degree hD₁
      rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul,
        degree_divisorRestrict
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne')
    rw [abelSum_coverAbel_transport 𝒞 ι hE n _ D hdeg, TateModule.levelMap_apply, ← hD₂, ← hg,
      ← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp, hgγ]
    congr 3
    refine AlgHom.ext fun c ↦ ?_
    simp [AlgEquiv.autCongr_apply]
  · have hζK : ζ m ∈ Kbar K F :=
      mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hp (by rw [hζ]; exact isAlgebraic_one))
    have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    have : CharZero (Kbar K F) :=
      charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
    have : NeZero ((p : ℕ) : Kbar K F) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
    have : ∀ i, HasEnoughRootsOfUnity (Kbar K F) (p ^ i) := fun i ↦ inferInstance
    have hγζ : γ (ζ m) = ζ m ^ (PadicInt.toZModPow m
        (((χ.comp ιG) (OuterPullback.proj (ρ.comp ιG) y₀) : ℤ_[p]ˣ) : ℤ_[p])).val := by
      have h1 := cyclotomicCharacter.spec p (res K F γ).toRingEquiv (⟨ζ m, hζK⟩ : Kbar K F)
        (n := m) (Subtype.ext (by simpa using hζ))
      rw [MonoidHom.comp_apply, show OuterPullback.proj (ρ.comp ιG) y₀ = σ from rfl, hιG,
        MonoidHom.comp_apply]
      change _ = ζ m ^ (PadicInt.toZModPow m
        ((χ (π (Standard.decompHom ιv σ)) : ℤ_[p]ˣ) : ℤ_[p])).val
      rw [← hgγ, hcyc]
      exact (res_apply_coe K F γ ⟨ζ m, hζK⟩).symm.trans
        ((congrArg Subtype.val h1).trans (by simp))
    rw [hmk]
    exact HasShapiroKummer.map_of_act (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) hH _ hy₀ hy₀H
      ζ hζ hγζ hD₃

-- The statement keeps the section's `[CharZero F]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **Under `φ` and `π_n`, the deck transformations of `C_{n,K̄}` are those of `Z_n`** (draft §5,
splitglobal.tex l.174–183: "The same local calculation applies to `Z_n`"; splitlocal.tex l.50–71:
`π_n : C_n → Z_n` "is the quotient indicated", and the brackets of eq:smallE are its deck
transformations). In the setting of `IsLocalKummerPair.pushPull`, there is a sign `ε = ±1` such
that for `x ∈ T_pJ_X` the map `g : J_n(K̄) → J'_n(k̄)` (along `ι_K = ι_v ∘ ι⁻¹`, `φ` and `π_n`)
carries the pushforward along the deck transformation `τ_n(x mod p^n)` of `C_{n,K̄}` to the
pushforward along the deck transformation `[ε x']` of `Z_{n,Ω}` (`deckTate`), after base change
to `Ω` along `j`; here `x' ∈ T_pJ_{X_k}(Ω)` is the image of `x` (`CoverTower.localTate`).

Why it is true: `isoC ∘ φ : C_{n,k} ≅ C` lies over `X_k` (`hφ`), and the maps `C_{n,k} → J_X` of
`C_n` and of the local cover `C = X_k ×_{J,[p^n]} J` (`LocalCover.toJac`) have the same `p^n`-th
multiple `AJ ∘ π_n` up to a constant, so they differ by a constant, as `[p^n]` is étale and `C_n`
is connected. So `isoC ∘ φ` carries `τ_n(t)`, which translates the map to `J_X` by `t`
(`CoverTower.τ_φ`), to the translation of `C` by the image of `t` (`LocalCover.translate_toJac`),
which descends along `C → Z_n` to the deck transformation `[t]` (`CoverQuotient.π_deckHom`); and
pushforward on Jacobians is functorial. With the conventions of `CoverTower.τ_φ` and
`LocalCover.translate`, which both add `t`, the sign is `1`. `Proof-QuotientNorm.md` §4 (#2375)
uses the same compatibility of the deck maps with `C → Z_n` (`CoverQuotient.π_deckHom`): there
`δ` acts on functions by pullback along the deck map, so `δ⁻¹` pushes divisors forward.

Proof: from `SmoothProjCurve.exists_aut_baseChange`,
`CoverTower.deck_baseChange_comp_eq_translateT`, `CoverQuotient.π_deckHom`,
`SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward`,
`SmoothProjCurve.AbelJacobiSystem.symm_toBaseChange_endPointHom_autAction` and
`CoverTower.coe_proj_localTate`, with `ε = 1`. -/
theorem CoverTower.exists_localKummer_autAction_eq_deckTate (ι : Kbar K F ≃ₐ[K] k̄ K)
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) (b n : ℕ) (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) {C : SmoothProjCurve k}
    (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n)) (𝒥C : C.AbelJacobiSystem)
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n)) :
    ∃ ε : ℤˣ, ∀ (x : 𝒞.T) (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)),
      (AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j
        (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
          ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
            ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
              ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)))))
          (AbelianVariety.endPointHom (𝒞.𝒥 n).J (AlgebraicGeometry.AbelianVariety.End.toHom
            ((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n)
              (𝒞.τ n (Multiplicative.ofAdd (TateModule.proj n x))))) P))) =
        AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom
            (𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul
              (deckTate qZ ((ε : ℤ) • 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j x))))) Ωv
          ((AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j
            (((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
              ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom)
                (k̄ k)).comp
                ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
                  ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom))))) P))) := by
  let : Algebra K Ωv := Algebra.compHom Ωv (algebraMap K k)
  have : IsScalarTower K k Ωv := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨1, fun x P ↦ ?_⟩
  obtain ⟨σ', hσ'⟩ := SmoothProjCurve.exists_aut_baseChange (k := k) (𝒞.C n)
    ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom))
    (𝒞.τ n (Multiplicative.ofAdd (TateModule.proj n x)))
  have hχ := 𝒞.deck_baseChange_comp_eq_translateT
    ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)) n (φ.hom ≫ isoC.hom)
    (by rw [Category.assoc]; exact hφ) (Multiplicative.ofAdd (TateModule.proj n x))
    (TateModule.proj n (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j x))
    (𝒞.coe_proj_localTate (ιv.comp ι.symm.toAlgHom) j x n) σ' hσ'
  let y₀ : ((𝒞.C n).baseChangeCurve k).Point Ωv :=
    SmoothProjCurve.extendPoint ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom))
      (𝒞.c₀ n) ≫ (SmoothProjCurve.curveTowerIso k Ωv (𝒞.C n)).inv
  let t' : Torsion (𝒞.𝒥X.baseChange k) Ωv (p ^ n) :=
    TateModule.proj n (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j x)
  have hΦ : σ'.hom ≫ SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv =
      SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv ≫ qZ.deckHom t' := by
    change σ'.hom ≫ (baseChangeOver k Ωv).map (φ.hom ≫ isoC.hom ≫ qZ.π) =
      (baseChangeOver k Ωv).map (φ.hom ≫ isoC.hom ≫ qZ.π) ≫ qZ.deckHom t'
    rw [← Category.assoc φ.hom, Functor.map_comp, ← Category.assoc, hχ, Category.assoc,
      Category.assoc, qZ.π_deckHom]
  have hcomp : ((𝒞.𝒥 n).baseChange k).pushforwardAt ((𝒞.𝒥 n).baseChange k) Ωv σ'.hom y₀ ≫
      ((𝒞.𝒥 n).baseChange k).pushforwardAt 𝒥Z Ωv
        (SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv) y₀ =
      ((𝒞.𝒥 n).baseChange k).pushforwardAt 𝒥Z Ωv
        (SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv) y₀ ≫
          𝒥Z.pushforwardAt 𝒥Z Ωv (qZ.deckHom t') qZ.basePointΩ := by
    rw [SmoothProjCurve.AbelJacobiSystem.pushforwardAt_eq 𝒥Z 𝒥Z Ωv (qZ.deckHom t')
        qZ.basePointΩ (y₀ ≫ SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv),
      ← SmoothProjCurve.AbelJacobiSystem.pushforwardAt_comp _ 𝒥Z 𝒥Z, ← hΦ,
      SmoothProjCurve.AbelJacobiSystem.pushforwardAt_comp _ ((𝒞.𝒥 n).baseChange k) 𝒥Z,
      SmoothProjCurve.AbelJacobiSystem.pushforwardAt_eq _ 𝒥Z Ωv
        (SmoothProjCurve.baseChangeMap (φ.hom ≫ isoC.hom ≫ qZ.π) Ωv) (y₀ ≫ σ'.hom) y₀]
  have hdeck : AlgebraicGeometry.AbelianVariety.End.toHom (𝒥Z.autAction Ωv qZ.basePointΩ
      (Additive.toMul (deckTate qZ (((1 : ℤˣ) : ℤ) •
        𝒞.localTate (ιv.comp ι.symm.toAlgHom) j x)))) =
      𝒥Z.pushforwardAt 𝒥Z Ωv (qZ.deckHom t') qZ.basePointΩ := by
    rw [Units.val_one, one_zsmul]
    rfl
  refine (SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward (𝒞.𝒥 n) 𝒥C 𝒥Z φ.hom
    (isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j y₀ _).trans ?_
  rw [SmoothProjCurve.AbelJacobiSystem.symm_map_pointHom_pushforward (𝒞.𝒥 n) 𝒥C 𝒥Z φ.hom
    (isoC.hom ≫ qZ.π) (ιv.comp ι.symm.toAlgHom) j y₀ P,
    SmoothProjCurve.AbelJacobiSystem.symm_toBaseChange_endPointHom_autAction (𝒞.𝒥 n) _
      (𝒞.c₀ n) _ y₀ σ' hσ' P, hdeck]
  have h := DFunLike.congr_fun (congrArg (fun g ↦ AbelianVariety.pointHom g Ωv) hcomp)
    ((AV.baseChangePointEquiv (k := Ωv) ((ofTC (𝒞.𝒥 n).J).baseChange k) Ωv).symm
      (AV.toBaseChange (k := k) (ofTC (𝒞.𝒥 n).J)
        ((ofTC (𝒞.𝒥 n).J).map ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom)) P)))
  simp only [AbelianVariety.pointHom_comp] at h
  exact h

omit [CharZero F] [IsTopologicalGroup G] in
/-- **The partners of the translated pairs sum to `e x`** (draft §5, splitglobal.tex l.174–183;
splitlocal.tex l.64–71, eq:smallE). In the setting of `IsLocalKummerPair.pushPull`, let `g` be
any map `J_n(K̄) → J'_n(k̄)` carrying the deck transformations `τ_n(t)` to `[ε' t]`
(`CoverTower.exists_localKummer_autAction_eq_deckTate`), and let `δ_x ∈ Gal(Ω/K̄ · F)` lift the
representatives of `x ∈ Δ_{H'}/Δ_H` and act on `K̄ · F_n` as `τ_x`. Then for a divisor `D` of
degree zero, `Σ_x g(ι(Σ τ_x D)) = e(g(ι(Σ D)))`: by `CoverTower.IsDeckLevel`, `δ_x⁻¹` moves the
generic point of `C_{n,K̄}` by `τ_n(-θ(d̄_x))`, so each term is `[-ε' θ(d̄_x)] g(ι(Σ D))`
(`CoverTower.map_abelSum_transport`), the `-ε' θ(d̄_x)` run over the image of `p^{b-1} W'` in
`T_{b,n}` (`sum_quotient_levelStabRel_eq_finsum`), and `e` and its base change to `Ω` agree on
`J'_n(k̄)` (`AbelianVariety.baseChangePointEquiv_symm_map_pointHom`).

Convention: `δ_x` acts on functions by pullback along the deck map `τ_n(θ_n(d̄_x))`
(`CoverTower.IsDeckLevel`), so `τ_x D` is the pushforward of `D` along its inverse. In
`Proof-QuotientNorm.md` §4 (#2375) translation by `t` gives the divisor `δ⁻¹ D` for a lift `δ` of
`t`, so `τ_x D` belongs to the translation by `-x`; inversion permutes the image of `p^{b-1} W'`,
which is why the sign `-ε'` does not change the sum. -/
theorem CoverTower.map_abelSum_sum_transport_eq_pointHom (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔ 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t)) ∈
      connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ωv p))
    (hWθ : ∀ t, t ∈ W ↔ 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t)) ∈ W')
    (hW : IsImageStable (ρ.comp ιG) W) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (e : AlgebraicGeometry.AbelianVariety.End 𝒥Z.J)
    (he : AlgebraicGeometry.AbelianVariety.End.baseChange 𝒥Z.J Ωv e =
      ∑ᶠ y ∈ (wImage 𝒢 hV p b n W' : Set (levelQuot (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n)),
        𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckQuot qZ y)))
    (g : (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ (ofTC 𝒥Z.J).Point (k̄ k)) {ε' : ℤˣ}
    (hg : ∀ (x : 𝒞.T) (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)),
      (AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j
        (g (AbelianVariety.endPointHom (𝒞.𝒥 n).J (AlgebraicGeometry.AbelianVariety.End.toHom
          ((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n)
            (𝒞.τ n (Multiplicative.ofAdd (TateModule.proj n x))))) P))) =
        AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom
            (𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul
              (deckTate qZ ((ε' : ℤ) • 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j x))))) Ωv
          ((AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j (g P))))
    [Fintype (levelStab (s.comap ιG hιc) (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) ⧸
        levelStabRel (H := localLevel (ρ.comp ιG) p hL b n) (s.comap ιG hιc))]
    (δ : levelStab (s.comap ιG hιc) (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) ⧸
        levelStabRel (H := localLevel (ρ.comp ιG) p hL b n) (s.comap ιG hιc) → (res K F).ker)
    (hδ : ∀ x, inclK (project K F p (δ x)) = (x.out : geomKernel (ρ.comp ιG)))
    (τ : levelStab (s.comap ιG hιc) (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) ⧸
        levelStabRel (H := localLevel (ρ.comp ιG) p hL b n) (s.comap ιG hιc) →
          coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n)
    (hτ : ∀ x z, (τ x z : Ω F) = (δ x : Gal(Ω F/F)) z)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (hD : TauCeti.Divisor.degree D = 0) :
    g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n)
        (∑ x, AbelKummer.transport (RingEquiv.refl (Kbar K F)) (τ x).toRingEquiv
          (fun c ↦ (τ x).commutes c) D))) =
      AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom e) (k̄ k)
        (g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D))) := by
  have hj := PointKummer.map_injective (ofTC 𝒥Z.J) j (RingHom.injective j.toRingHom)
  apply (AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm.injective.comp hj
  -- `δ_x⁻¹` moves the generic point by `τ_n(θ_n(d̄_x⁻¹))`, and `τ_x` is the action of `δ_x`.
  have hsummand : ∀ x, (AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm
      ((ofTC 𝒥Z.J).map j (g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum
        (coverAbel 𝒞 ι hE n) (AbelKummer.transport (RingEquiv.refl (Kbar K F))
          (τ x).toRingEquiv (fun c ↦ (τ x).commutes c) D))))) =
      AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom
          (𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckTate qZ ((ε' : ℤ) •
            𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul
              ((project K F p (δ x)⁻¹ : GeomTate K F p))))))))) Ωv
        ((AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j
          (g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D))))) :=
      fun x ↦ by
    rw [𝒞.map_abelSum_transport ι hE n (hθ n (δ x)⁻¹) (τ x)
      (fun z ↦ by rw [hτ x z, Subgroup.coe_inv, inv_inv]) D hD, hθT]
    exact hg _ _
  have hsum : ∑ x, 𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckTate qZ ((ε' : ℤ) •
      𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul
        ((project K F p (δ x)⁻¹ : GeomTate K F p))))))) =
      ∑ᶠ y ∈ (wImage 𝒢 hV p b n W' : Set (levelQuot (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n)),
        𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckQuot qZ y)) := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
      (sum_quotient_levelStabRel_eq_finsum (s.comap ιG hιc)
        (θT.trans (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j)) hL hW hLθ hWθ b n
        (N := levelSubmodule (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n) rfl
        (fun x ↦ project K F p (δ x)) hδ
        (fun y ↦ 𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckQuot qZ y))) (-ε'))
    simp only [map_inv, QuotientGroup.mk_inv, ofMul_inv, map_neg, map_zsmul, Submodule.mkQ_apply,
      deckQuot_mk, AddEquiv.trans_apply, smul_neg, Units.val_neg, neg_smul]
  change _ = (AV.baseChangePointEquiv (k := Ωv) (ofTC 𝒥Z.J) Ωv).symm ((ofTC 𝒥Z.J).map j
    (AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom e) (k̄ k) _))
  rw [AbelianVariety.baseChangePointEquiv_symm_map_pointHom, he, ← hsum,
    AbelianVariety.pointHom_toHom_sum]
  simp only [Function.comp_apply, map_sum]
  exact (Finset.sum_congr rfl fun x _ ↦ hsummand x).trans (AddMonoidHom.finsetSum_apply _ _ _).symm

-- The statement keeps the section's `[IsTopologicalGroup G]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **`N_W` on local Kummer pairs is the sum of the deck transformations `[p^{b-1} w]` of `Z_n`**
(draft §5, splitglobal.tex l.174–183; splitlocal.tex l.58–70, eq:smallE). In the setting of
`CoverTower.abelSum_divisorRestrict_zQuotient`, let also `W = θ⁻¹(W')`, and let `e ∈ End(J'_n)` be
defined over `k` with base change `Σ_{w ∈ W'} [p^{b-1} w]` to `Ω` (as `|W'| − smallE` is, by
`exists_smallE_descent`). If `x` is a partner of `u` along `g` (`IsLocalKummerPair`), then `e x`
is a partner of `N_W u`, where `N_W` is the pushforward to the level `p^{b-1} W + p^b L + p^n T`
followed by the pullback (`levelEdgeCoeffsPushPull`).

Proof sketch. `N_W` is the sum of the translations by `t ∈ (p^{b-1} W + p^b L + p^n T)/(p^b L +
p^n T)`, which `θ` maps onto the image of `p^{b-1} W'` in `T_{b,n}` (`wImage`). Under Shapiro and
Kummer theory, translation by `t` is conjugation by a lift `δ ∈ Gal(Ω/K̄ · F)`, which moves a
witness `(a, D)` of `(u, x)` to `(δ a, δ D)`. On `K̄ · F_n`, `δ` is the deck transformation
`τ_n(θ_n t)` (`CoverTower.IsDeckLevel`), which through `φ` and `π_n` is the deck transformation
`[θ t]` of `Z_{n,k̄}` or its inverse (`deckQuot`; the inversion does not change the sum over
`W'`). So `g(ι(Σ δ D)) = [θ t] g(ι(Σ D))`, and the sum of these partners is `e x`, since `e` and
its base change agree on `J'_n(k̄) ⊆ J'_n(Ω)`.

Proof: from `CoverTower.map_abelSum_sum_transport_eq_pointHom`,
`zsmul_divisorRestrict_sum_transport` and `HasShapiroKummer.pushPull`, with the witness
`(∏_x δ_x a, Σ_x δ_x D)` for lifts `δ_x ∈ Gal(Ω/K̄ · F)` of the representatives `x` of
`Δ_{H'}/Δ_H`. Translation by `t` takes `(a, D)` to `(δ⁻¹ a, δ⁻¹ D)` for a lift `δ` of `t`
(`Proof-QuotientNorm.md` §4, #2375; `HasShapiroKummer.levelDeckV_single`), so the term of `x` is
the translation by `-x`; inversion permutes `Δ_{H'}/Δ_H`, so the sum is the same. -/
theorem IsLocalKummerPair.pushPull (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔ 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t)) ∈
      connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ωv p))
    (hWθ : ∀ t, t ∈ W ↔ 𝒞.localTate (ιv.comp ι.symm.toAlgHom) j (θT (Additive.ofMul t)) ∈ W')
    (hW : IsImageStable (ρ.comp ιG) W) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    (ζ : ℕ → Ω F) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m))
    [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
    [Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n))]
    (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))
    (e : AlgebraicGeometry.AbelianVariety.End 𝒥Z.J)
    (he : AlgebraicGeometry.AbelianVariety.End.baseChange 𝒥Z.J Ωv e =
      ∑ᶠ y ∈ (wImage 𝒢 hV p b n W' : Set (levelQuot (𝒞.𝒥X.baseChange k) z 𝒢 hV p b n)),
        𝒥Z.autAction Ωv qZ.basePointΩ (Additive.toMul (deckQuot qZ y)))
    {m : ℕ}
    {u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V}
    {x : TateModuleLevel p ((ofTC 𝒥Z.J).Point (k̄ k)) m}
    (h : IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH
      ((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
        ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
          ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
            ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom))))) u x) :
    IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH
      ((AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
        ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
          ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
            ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)))))
      ((levelEdgeCoeffsPushPull p (s.comap ιG hιc) (χ.comp ιG) m
        (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
          (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) hH).u u)
      (TateModule.levelMap
        (AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom e) (k̄ k)) m x) := by
  classical
  -- The proof does not need `2 ≤ genus K F`.
  have _ := hg
  obtain ⟨a, D, hND, hDx, hK⟩ := h
  -- The finite quotient `Δ_{H'}/Δ_H` and lifts `δ x ∈ Gal(Ω/K̄ · F)` of its representatives.
  have := isTopologicalGroup_gamma (ρ.comp ιG) hD
  have hH' : IsOpen (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n) : Set (Gamma (ρ.comp ιG))) :=
    Subgroup.isOpen_mono (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
      (bnSubgroup_le_bnwSubgroup L W b n)) hH
  have := finiteIndex_levelStabRel (H := localLevel (ρ.comp ιG) p hL b n)
    (s.comap ιG hιc) (hρ.comp hιc) hH hH'
  let : Fintype (levelStab (s.comap ιG hιc) (gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) ⧸
        levelStabRel (H := localLevel (ρ.comp ιG) p hL b n) (s.comap ιG hιc)) :=
    Fintype.ofFinite _
  have hlift : ∀ x : levelStab (s.comap ιG hιc) (gammaSubgroup (ρ.comp ιG)
      (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n)) ⧸
        levelStabRel (H := localLevel (ρ.comp ιG) p hL b n) (s.comap ιG hιc),
      ∃ σ : (res K F).ker, inclK (project K F p σ) = (x.out : geomKernel (ρ.comp ιG)) := by
    intro x
    obtain ⟨d, hd⟩ := (OuterPullback.incl (ρ.comp ιG)).rangeRestrict_surjective
      (x.out : geomKernel (ρ.comp ιG))
    obtain ⟨σ, rfl⟩ := project_surjective K F p d
    exact ⟨σ, hd⟩
  choose δ hδ using hlift
  -- `δ x` acts on `K̄ · F_n` and on `B_H` as `τ x` and `τB x`.
  have hU := geomStab_normal (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)
  choose τ hτ using fun x ↦ exists_algEquiv_coverGeomField hF hcont hres (hab · · n) (δ x).2
  choose τB hτB using fun x ↦ exists_algEquiv_of_forall_mem (δ x).2
    (fun z hz ↦ apply_mem_levelCoverField_of_normal hF hcont hres (hab · · n) hU (δ x).2 hz)
    (fun z hz ↦ apply_mem_levelCoverField_of_normal hF hcont hres (hab · · n) hU
      (inv_mem (δ x).2) hz)
  have hcomp : ∀ x z, τ x (algebraMap (levelCoverField f p n
      (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) (coverGeomField f p n) z) =
      algebraMap _ (coverGeomField f p n) (τB x z) := fun x z ↦ Subtype.ext (by
    change (τ x _ : Ω F) = (τB x z : Ω F)
    rw [hτ x, hτB x]
    rfl)
  refine ⟨∏ x, Units.map (τB x : _ →* _) a, ∑ x, AbelKummer.transport (RingEquiv.refl (Kbar K F))
    (τ x).toRingEquiv (fun c ↦ (τ x).commutes c) D, ?_, ?_, ?_⟩
  · -- `p^m N(Σ δ D) = div (∏ δ a)`.
    exact zsmul_divisorRestrict_sum_transport (hE n) _ Finset.univ τ τB hcomp hND
  · -- `g(ι(Σ Σ δ D)) = e x`.
    obtain ⟨ε', hε'⟩ :=
      𝒞.exists_localKummer_autAction_eq_deckTate ι ιv 𝒢 hV j b n qZ 𝒥Z isoC 𝒥C φ hφ
    rw [TateModule.levelMap_apply, ← hDx]
    exact 𝒞.map_abelSum_sum_transport_eq_pointHom s ι hE hθT hθ ιv ιG hιc 𝒢 hV j hLθ hL W' hWθ
      hW b n qZ 𝒥Z e he _ hε' δ hδ τ hτ D (degree_eq_zero_of_zsmul_divisorRestrict (hE n) _
        (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) hND)
  · -- `∏ δ a` has the Kummer character `ζ_m^{Sh(N_W u)}`.
    exact HasShapiroKummer.pushPull (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) hH
      _ (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n)) δ hδ ζ (hζ m).pow_eq_one τB hτB hK

end Geometry

end SectionConjecture
