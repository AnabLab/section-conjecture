import SectionConjecture.PartI.SplitLocal
import SectionConjecture.PartI.TranslationQuotient
import SectionConjecture.Foundations.GaloisDense
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.Standard.GaloisTensor

/-!
# The objects of §4 (#586)

Item L2 of the Theorem 5.1 work list (#557, #586), second part: what the draft says about the
objects defined in `LocalCoverQuotient.lean` and `SplitLocal.lean` (splitlocal.tex l.13–75).

* `exists_coverQuotient` (proved): the quotient `C_N / H` exists for `H ⊆ J[N](Ω)` stable under
  `Aut(Ω/k)`, so `Y_n`, `Z_n` and the `D_{χ,n}` exist;
* `exists_smallE_descent` (proved): "the rational projector `E` is defined over `k`" (l.72–74): `|W| E`
  descends to `k` when `L` and `W` are Galois stable;
* `projectorNum_mul_self` (proved): `(|W| E)² = |W| (|W| E)` over `Ω`, and `smallE_mul_self`
  (proved), the same over `k`, by injectivity of base change; so `a_n i_n = [|W|]`
  (`imageIncl_imageProj`, proved from it by `AbelianVariety.comp_eq_mulBy_of_mul_self`);
* `card_wImage` (proved): `w ↦ p^{b-1} w` identifies `W/pL` with its image in `T_{b,n}`, so
  `|W| = p^f` for the draft's `W` of dimension `f`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture

namespace LocalCover

open scoped CategoryTheory.MonObj CategoryTheory.Obj

section

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)

private theorem specMap_pointMorph_of_tower (σ : Ω ≃ₐ[k] Ω) (t : (ofTC 𝒥.J).Point Ω) :
    SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ pointMorph 𝒥 k t =
      pointMorph 𝒥 k ((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K) t) := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  apply (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm.injective
  change (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm
      (SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 t)) =
    (adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver).symm
      ((adj.homEquiv (SAV.spec k Ω) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 ((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K) t)))
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K k)))).map
      (SAV.specMap (σ : Ω →ₐ[k] Ω)) ≫ specTower =
        specTower ≫ SAV.specMap ((σ : Ω →ₐ[k] Ω).restrictScalars K) := by
    apply Over.OverMorphism.ext
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp
    rfl
  rw [← Category.assoc, h, Category.assoc]
  rfl

end

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

/-- The action of `σ ∈ Aut(Ω/k)` on `J[N](Ω)`. -/
def torsionGalois (σ : Ω ≃ₐ[k] Ω) (N : ℕ) : Torsion 𝒥 Ω N →+ Torsion 𝒥 Ω N :=
  AddMonoidHom.codRestrict (((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K)).comp
    (Torsion 𝒥 Ω N).subtype) (Torsion 𝒥 Ω N) fun t ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype, Torsion.nsmul t, map_zero])

open Limits in
/-- Descend the Galois-stable subgroup of torsion points to a group scheme and keep
the effective quotient it defines (draft §4, `splitlocal.tex` l.21–33 and l.52–60). -/
theorem exists_coverQuotient_with_kernelPair [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    (H : AddSubgroup (Torsion 𝒥 Ω N)) (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H) :
    ∃ (G : Over (Spec (.of k))) (i : G ⟶ (jac 𝒥 k).toOver) (hi : TranslationSubgroup 𝒥 N i),
      Set.range (fun x : SAV.spec k Ω ⟶ G ↦ x ≫ i) =
        Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) H ∧
      ∃ q : CoverQuotient 𝒥 z Ω N H, IsFinite q.π.left ∧ Etale q.π.left ∧ Surjective q.π.left ∧
        IsKernelPair q.π.left (prod.snd : G ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N).left (hi.target z).left := by
  obtain ⟨T, j, hf, he, hjm, hjN, hj⟩ := exists_mulKernel 𝒥 k hN
  let S : Set (SAV.spec k Ω ⟶ T) :=
    {w | ∃ t ∈ H, w ≫ j = pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)}
  have hS (σ : Ω ≃ₐ[k] Ω) (w : SAV.spec k Ω ⟶ T) (hw : w ∈ S) :
      Standard.specGalHom σ ≫ w ∈ S := by
    obtain ⟨t, ht, ht'⟩ := hw
    refine ⟨torsionGalois 𝒥 σ N t, hH σ (AddSubgroup.mem_map.mpr ⟨t, ht, rfl⟩), ?_⟩
    rw [Category.assoc, ht']
    exact specMap_pointMorph_of_tower 𝒥 σ t
  obtain ⟨G, i, hi, -, -, hG, hGe, hGi⟩ := Standard.exists_finiteEtale_subscheme T S hS
  have hsub := translationSubgroup_of_torsion_points j hjN (fun u ↦ hj u) i H (fun w ↦ by
    change w ∈ Set.range (fun x : SAV.spec k Ω ⟶ G ↦ x ≫ i) ↔ w ∈ S
    rw [hGi])
  suffices h : Set.range (fun x : SAV.spec k Ω ⟶ G ↦ x ≫ i ≫ j) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) H from
    ⟨G, i ≫ j, hsub, h, hsub.exists_effective_coverQuotient z hN H h⟩
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≫ i ∈ S := by rw [← hGi]; exact ⟨x, rfl⟩
    obtain ⟨t, ht, hx⟩ := hx
    exact ⟨t, ht, hx.symm.trans (Category.assoc x i j)⟩
  · rintro ⟨t, ht, rfl⟩
    have htN : (pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) ^ N = 1 := by
      rw [← pointMorph_nsmul, Torsion.nsmul, pointMorph_zero]
    obtain ⟨w, hw⟩ := hj _ htN
    have hwS : w ∈ S := ⟨t, ht, hw⟩
    rw [← hGi] at hwS
    obtain ⟨x, rfl⟩ := hwS
    exact ⟨x, (Category.assoc _ _ _).symm.trans hw⟩

/-- **Quotients of the local covers exist** (splitlocal.tex l.21–33 and l.52–60, where `Y_n` is the
pushout of the division torsor by the étale quotient of `𝒜[p^n]` and `Z_n = C_b ×_{Y_b} Y_n`; and
l.104–113 for `D_{χ,n}`). Let `char k = 0`, `Ω` algebraically closed, `N > 0` and `H ⊆ J[N](Ω)` a
subgroup stable under `Aut(Ω/k)`. Then `C_N / H` exists as a smooth projective geometrically
integral curve over `k`.

Proof: `C_N` is a smooth projective geometrically connected curve (`exists_smoothProjCurve`).
`H` descends to a finite étale subgroup scheme `𝓗` of `A[N]` (Galois descent; all points of
`A[N]` are defined over `k̄ ⊆ Ω` since `char k = 0`), which acts freely on `C_N` by translation.
The quotient of a quasi-projective scheme by a free action of a finite group scheme exists and
`C_N → C_N / 𝓗` is an `𝓗`-torsor (D. Mumford, *Abelian Varieties*, 1970, §12, Theorem 1; SGA 1,
Exposé V, Proposition 1.8 for finite constant groups after base change). A torsor quotient is a
quotient in the category of all schemes (descent along the fppf covering), and so is its base
change to `Ω`, where `𝓗` becomes the constant group `H`. The proof uses the finite étale equivalence relation
on the local cover and its affine orbit neighborhoods over the base curve. -/
theorem exists_coverQuotient [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    (H : AddSubgroup (Torsion 𝒥 Ω N)) (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H) :
    Nonempty (CoverQuotient 𝒥 z Ω N H) := by
  obtain ⟨_, _, _, _, q, -⟩ := exists_coverQuotient_with_kernelPair 𝒥 z hN H hH
  exact ⟨q⟩

end LocalCover

namespace SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

variable (𝒥 p) in
/-- The action of `σ ∈ Aut(Ω/k)` on `T = T_p J(Ω)`. -/
def galoisTate (σ : Ω ≃ₐ[k] Ω) : tate 𝒥 Ω p →ₗ[ℤ_[p]] tate 𝒥 Ω p :=
  TauCeti.TateModule.mapLinearMap ((ofTC 𝒥.J).map (σ : Ω →ₐ[k] Ω))

end SplitLocal

section

open Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace LocalCover

open Standard (galoisConj galoisConj_fst galoisConj_snd spec_map_galois_comp)

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

private theorem specMap_pointMorph (σ : Ω ≃ₐ[k] Ω) (t : (ofTC 𝒥.J).Point Ω) :
    SAV.specMap (σ : Ω →ₐ[k] Ω) ≫ pointMorph 𝒥 k t =
      pointMorph 𝒥 k ((ofTC 𝒥.J).map (σ : Ω →ₐ[k] Ω) t) :=
  specMap_pointMorph_of_tower 𝒥 σ t

/-- Galois conjugation of a translation acts on its translating torsion point. -/
theorem galoisConjHom_translateT (σ : Ω ≃ₐ[k] Ω) {N : ℕ} (t : Torsion 𝒥 Ω N) :
    galoisConjHom σ (translateT 𝒥 z t) = translateT 𝒥 z (torsionGalois 𝒥 σ N t) := by
  let W := cover 𝒥 z N
  let g : coverΩ 𝒥 z Ω N ⟶ coverΩ 𝒥 z Ω N :=
    Over.homMk (galoisConj W σ) (by
      change galoisConj W σ ≫ pullback.snd W.hom sΩ ≫ sΩ = pullback.snd W.hom sΩ ≫ sΩ
      rw [← Category.assoc, galoisConj_snd, Category.assoc, spec_map_galois_comp])
  have hg_fst : g ≫ fstΩ 𝒥 z Ω N = fstΩ 𝒥 z Ω N := by
    apply Over.OverMorphism.ext
    exact galoisConj_fst W σ
  have hg_snd : g ≫ sndΩ 𝒥 z Ω N = sndΩ 𝒥 z Ω N ≫ SAV.specMap (σ : Ω →ₐ[k] Ω) := by
    apply Over.OverMorphism.ext
    exact galoisConj_snd W σ
  let t' := torsionGalois 𝒥 σ N t
  have hτ : g ≫ (Over.map sΩ).map (translateT 𝒥 z t) ≫ fstΩ 𝒥 z Ω N =
      (Over.map sΩ).map (translateT 𝒥 z t') ≫ fstΩ 𝒥 z Ω N := by
    rw [map_translateΩ_fstΩ, map_translateΩ_fstΩ]
    refine hom_ext 𝒥 z ?_ ?_
    · simp only [Category.assoc, translateBy_toCurve, reassoc_of% hg_fst]
    · simp only [Category.assoc, translateBy_toJac, MonObj.comp_mul,
        reassoc_of% hg_fst, reassoc_of% hg_snd, specMap_pointMorph]
      rfl
  apply hom_ext_projΩ
  apply Over.OverMorphism.ext
  change (galoisConjHom σ (translateT 𝒥 z t)).left ≫ pullback.fst W.hom sΩ =
    (translateT 𝒥 z t').left ≫ pullback.fst W.hom sΩ
  dsimp only [W]
  simp only [galoisConjHom_left, Category.assoc, galoisConj_fst]
  exact congrArg Over.Hom.left hτ

/-- The descended deck translation is conjugated by acting on its translating torsion point. -/
theorem galoisConjAut_deck (σ : Ω ≃ₐ[k] Ω) {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (q : CoverQuotient 𝒥 z Ω N H) (t : Torsion 𝒥 Ω N) :
    galoisConjAut σ q.curve.toOver (q.deck (Multiplicative.ofAdd t)) =
      q.deck (Multiplicative.ofAdd (torsionGalois 𝒥 σ N t)) := by
  apply Iso.ext
  rw [galoisConjAut_hom, CoverQuotient.deck_hom, CoverQuotient.deck_hom]
  apply q.homΩ_ext
  have hπ : galoisConjHom σ ((baseChangeOver k Ω).map q.π) = (baseChangeOver k Ω).map q.π :=
    (galoisConjHom_eq_self_iff σ _).2 (galoisConj_naturality q.π σ)
  rw [← hπ, ← galoisConjHom_comp, CoverQuotient.π_deckHom,
    galoisConjHom_comp, galoisConjHom_translateT, hπ, CoverQuotient.π_deckHom]
  rfl

end LocalCover

namespace SplitLocal

open LocalCover

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O} {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- The degree-`n` projection of a Tate-module element is Galois equivariant. -/
theorem torsionPoint_galoisTate (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    torsionPoint 𝒥 p n (galoisTate 𝒥 p σ t) =
      torsionGalois 𝒥 σ (p ^ n) (torsionPoint 𝒥 p n t) :=
  Subtype.ext rfl

/-- Conjugation of the deck action of a Tate-module representative on the geometric quotient. -/
theorem galoisConjAut_deckQuot_mk (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisConjAut σ qZ.curve.toOver (Additive.toMul (deckQuot qZ (Submodule.Quotient.mk t))) =
      Additive.toMul (deckQuot qZ (Submodule.Quotient.mk (galoisTate 𝒥 p σ t))) := by
  rw [deckQuot_mk, deckQuot_mk]
  change galoisConjAut σ qZ.curve.toOver (qZ.deck (Multiplicative.ofAdd (torsionPoint 𝒥 p n t))) =
    qZ.deck (Multiplicative.ofAdd (torsionPoint 𝒥 p n (galoisTate 𝒥 p σ t)))
  rw [galoisConjAut_deck, torsionPoint_galoisTate]

/-- Galois conjugation acts on the translating Tate-module element in the action on the Jacobian. -/
theorem galoisConjEndRing_autAction_deckQuot_mk (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisConjEndRing 𝒥Z.J σ
      (𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ (Submodule.Quotient.mk t)))) =
      𝒥Z.autAction Ω qZ.basePointΩ
        (Additive.toMul (deckQuot qZ (Submodule.Quotient.mk (galoisTate 𝒥 p σ t)))) := by
  rw [galoisConjEndRing_apply, ← SmoothProjCurve.AbelJacobiSystem.autAction_galoisConjAut,
    galoisConjAut_deckQuot_mk]

private theorem galoisTate_symm_apply_apply (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p σ.symm (galoisTate 𝒥 p σ t) = t := by
  refine TauCeti.TateModule.ext fun i ↦ Subtype.ext ?_
  let A := ofTC 𝒥.J
  change A.map σ.symm.toAlgHom (A.map σ.toAlgHom (TauCeti.TateModule.proj i t).val) =
    (TauCeti.TateModule.proj i t).val
  rw [← A.map_comp, show σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id k Ω from
    AlgHom.ext σ.symm_apply_apply, A.map_id]

private theorem galoisTate_mem_smul (S : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (σ : Ω ≃ₐ[k] Ω) (h : ∀ t ∈ S, galoisTate 𝒥 p σ t ∈ S) (c : ℤ_[p])
    {t : tate 𝒥 Ω p} (ht : t ∈ c • S) :
    galoisTate 𝒥 p σ t ∈ c • S := by
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists t c S).1 ht
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (h x hx)

/-- Stability of the connected Tate module implies stability of the level submodule. -/
theorem galoisTate_mem_levelSubmodule (σ : Ω ≃ₐ[k] Ω)
    (hL : ∀ t ∈ connected 𝒥 z 𝒢 hV p, galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    {t : tate 𝒥 Ω p} (h : t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n) :
    galoisTate 𝒥 p σ t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, galoisTate_mem_smul _ σ hL _ hx,
    _, galoisTate_mem_smul _ σ (fun _ _ ↦ Submodule.mem_top) _ hy, rfl⟩

variable
  (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
    galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)

/-- The Galois action induces a linear automorphism of the level quotient. -/
def galoisLevelQuot (σ : Ω ≃ₐ[k] Ω) :
    levelQuot 𝒥 z 𝒢 hV p b n ≃ₗ[ℤ_[p]] levelQuot 𝒥 z 𝒢 hV p b n := by
  let M := levelSubmodule 𝒥 z 𝒢 hV p b n
  let f (τ : Ω ≃ₐ[k] Ω) : (tate 𝒥 Ω p ⧸ M) →ₗ[ℤ_[p]] (tate 𝒥 Ω p ⧸ M) :=
    M.mapQ M (galoisTate 𝒥 p τ) (fun _ ht ↦ galoisTate_mem_levelSubmodule τ (hL τ) ht)
  have hf (τ : Ω ≃ₐ[k] Ω) : (f τ.symm).comp (f τ) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨t, rfl⟩ := M.mkQ_surjective x
    exact congrArg M.mkQ (galoisTate_symm_apply_apply τ t)
  exact LinearEquiv.ofLinearMap (f σ) (f σ.symm) (hf σ.symm) (hf σ)

/-- The quotient automorphism sends the class of a vector to the class of its conjugate. -/
@[simp]
theorem galoisLevelQuot_mk (σ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisLevelQuot (b := b) (n := n) hL σ (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk (galoisTate 𝒥 p σ t) :=
  rfl

/-- The inverse of the action of `σ` on the level quotient is the action of `σ.symm`. -/
theorem galoisLevelQuot_symm (σ : Ω ≃ₐ[k] Ω) :
    (galoisLevelQuot (b := b) (n := n) hL σ).symm = galoisLevelQuot hL σ.symm := by
  ext x
  rfl

variable (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
  (hW : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W)

include hW in
/-- The image of the distinguished submodule is Galois-stable at the quotient level. -/
theorem galoisLevelQuot_mem_wImage (σ : Ω ≃ₐ[k] Ω) {x : levelQuot 𝒥 z 𝒢 hV p b n}
    (hx : x ∈ wImage 𝒢 hV p b n W) :
    galoisLevelQuot hL σ x ∈ wImage 𝒢 hV p b n W := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact Submodule.mem_map_of_mem (galoisTate_mem_smul W σ (hW σ) _ ht)

/-- Galois conjugation permutes the elements indexed by the image of `W`. -/
def galoisWImage (σ : Ω ≃ₐ[k] Ω) :
    Equiv.Perm (wImage 𝒢 hV p b n W) :=
  (galoisLevelQuot (b := b) (n := n) hL σ).toEquiv.subtypeEquiv fun x ↦
    ⟨galoisLevelQuot_mem_wImage hL W hW σ, fun hx ↦ by
      change galoisLevelQuot hL σ x ∈ _ at hx
      have hh := galoisLevelQuot_mem_wImage hL W hW σ.symm hx
      rwa [← galoisLevelQuot_symm hL σ, LinearEquiv.symm_apply_apply] at hh⟩

include hL hW in
/-- The numerator of the projector is fixed by Galois conjugation. -/
theorem galoisConjEndRing_projectorNum (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (σ : Ω ≃ₐ[k] Ω) :
    galoisConjEndRing 𝒥Z.J σ (projectorNum qZ 𝒥Z W) = projectorNum qZ 𝒥Z W := by
  let e := galoisWImage (b := b) (n := n) hL W hW σ
  let f (x : levelQuot 𝒥 z 𝒢 hV p b n) :=
    𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x))
  have hf (x : levelQuot 𝒥 z 𝒢 hV p b n) :
      galoisConjEndRing 𝒥Z.J σ (f x) = f (galoisLevelQuot hL σ x) := by
    obtain ⟨t, rfl⟩ := (levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ_surjective x
    exact galoisConjEndRing_autAction_deckQuot_mk qZ 𝒥Z σ t
  change galoisConjEndRing 𝒥Z.J σ
    ((Nat.card (wImage 𝒢 hV p b n W) : ℤ) • 1 -
      ∑ᶠ x ∈ (wImage 𝒢 hV p b n W : Set _), f x) = _
  unfold projectorNum
  simp only [map_sub, map_zsmul, _root_.map_one, ← finsum_set_coe_eq_finsum_mem,
    AddEquivClass.map_finsum]
  congr 1
  refine finsum_eq_of_bijective e e.bijective ?_
  intro x
  exact hf x.val

end SplitLocal

end

namespace SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- **`E` is defined over `k`** (splitlocal.tex l.72–74, "The rational projector `E` is defined
over `k`"): if `L` and `W` are stable under `Aut(Ω/k)`, then `|W| E` on `(J'_n)_Ω` is the base
change of an endomorphism of `J'_n`. For `O` henselian (in the draft `k` is a `p`-adic field) `L`
is Galois stable: torsion points are algebraic over `k`, and over `k̄` the valuation `V` is the
unique extension of `O` (compare `GoodModel.map_mem_connectedTate` for the decomposition group);
in the draft `W` is Galois stable by construction (l.37–40).

Proof: an automorphism `σ` of `Ω/k` conjugates the translation by `t` to the translation by
`σ t`, because `C_N`, `π` and the group law are defined over `k`; so it conjugates `[x]` to
`[σ x]` (`autAction_galoisConjAut`), and it permutes the elements `p^{b-1} w` of `T_{b,n}`.
So `|W| E` is fixed by `Aut(Ω/k)`. The graphs of these automorphisms are dense in the double
fiber product `Spec Ω ×_k Spec Ω`, which is reduced. Thus invariance implies descent even
when `Ω` contains transcendental elements. -/
theorem exists_smallE_descent [CharZero k] [IsAlgClosed Ω] {b n : ℕ}
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (hW : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W) :
    ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W := by
  exact exists_end_of_galoisTensorHom_injective (Standard.galoisTensorHom_injective k Ω)
    𝒥Z.J (projectorNum qZ 𝒥Z W) (galoisConjEndRing_projectorNum hL W hW qZ 𝒥Z)

/-- The deck translations act on `(J'_n)_Ω` through `T_{b,n}`: `[x + y] = [x] [y]`. -/
theorem autAction_deckQuot_add {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (x y : levelQuot 𝒥 z 𝒢 hV p b n) :
    𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ (x + y))) =
      𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x)) *
        𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ y)) := by
  rw [map_add, toMul_add, _root_.map_mul]

/-- **`(|W| E)² = |W| (|W| E)` over `Ω`**: `S = Σ_{x ∈ wImage} [x]` satisfies `S² = |W| S`, since
`[x][y] = [x + y]` and `wImage` is a group. If `wImage` is infinite, both sides are `0`. -/
theorem projectorNum_mul_self {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    projectorNum qZ 𝒥Z W * projectorNum qZ 𝒥Z W =
      Nat.card (wImage 𝒢 hV p b n W) • projectorNum qZ 𝒥Z W := by
  set G := wImage 𝒢 hV p b n W
  set a : levelQuot 𝒥 z 𝒢 hV p b n → AbelianVariety.End (𝒥Z.J.baseChange Ω) :=
    fun x ↦ 𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x)) with ha_def
  have ha : ∀ x y, a (x + y) = a x * a y := autAction_deckQuot_add qZ 𝒥Z
  have ha0 : a 0 = 1 := by simp only [ha_def, map_zero, toMul_zero, _root_.map_one]
  have hP : projectorNum qZ 𝒥Z W = (Nat.card G : ℤ) • 1 - ∑ᶠ x ∈ (G : Set _), a x := rfl
  rcases subsingleton_or_nontrivial (AbelianVariety.End (𝒥Z.J.baseChange Ω)) with hsub | hnt
  · exact Subsingleton.elim _ _
  by_cases hfin : (G : Set (levelQuot 𝒥 z 𝒢 hV p b n)).Finite
  · set F := hfin.toFinset
    have hcard : Nat.card G = F.card := Nat.card_eq_card_finite_toFinset hfin
    have hS : ∑ᶠ x ∈ (G : Set _), a x = ∑ x ∈ F, a x := finsum_mem_eq_finite_toFinset_sum a hfin
    have hmem : ∀ x, x ∈ F ↔ x ∈ G := fun x ↦ hfin.mem_toFinset
    have hrow : ∀ x ∈ F, a x * ∑ y ∈ F, a y = ∑ y ∈ F, a y := by
      intro x hx
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun y ↦ x + y) (fun y ↦ -x + y) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        exact (hmem _).mpr (G.add_mem ((hmem x).mp hx) ((hmem y).mp hy))
      · intro y hy
        exact (hmem _).mpr (G.add_mem (G.neg_mem ((hmem x).mp hx)) ((hmem y).mp hy))
      · intro y _
        exact neg_add_cancel_left x y
      · intro y _
        exact add_neg_cancel_left x y
      · intro y _
        exact (ha x y).symm
    have hSS : (∑ y ∈ F, a y) * ∑ y ∈ F, a y = F.card • ∑ y ∈ F, a y := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hrow, Finset.sum_const]
    rw [hP, hS, hcard]
    set S := ∑ y ∈ F, a y
    have hC : ((F.card : ℤ) • (1 : AbelianVariety.End (𝒥Z.J.baseChange Ω))) =
        (F.card : AbelianVariety.End (𝒥Z.J.baseChange Ω)) := by
      rw [zsmul_one, Int.cast_natCast]
    rw [nsmul_eq_mul] at hSS
    rw [hC, nsmul_eq_mul]
    rw [sub_mul, mul_sub, mul_sub, hSS, (Nat.cast_commute F.card S).eq]
    abel
  · have hinf : (G : Set (levelQuot 𝒥 z 𝒢 hV p b n)).Infinite := hfin
    have hne : ∀ x, a x ≠ 0 := by
      intro x hx
      have h1 : a x * a (-x) = 1 := by rw [← ha, add_neg_cancel, ha0]
      rw [hx, zero_mul] at h1
      exact zero_ne_one h1
    have hS : ∑ᶠ x ∈ (G : Set _), a x = 0 := by
      apply finsum_mem_eq_zero_of_infinite
      rwa [Function.support_eq_univ hne, Set.inter_univ]
    have hcard : Nat.card G = 0 := by
      have : Infinite G := hinf.to_subtype
      exact Nat.card_eq_zero_of_infinite
    rw [hP, hS, hcard]
    simp

/-- **`(|W| E)² = |W| (|W| E)`** over `k` (eq:smallE: "the sum divided by `p^f` is an average over
a subgroup"). If `smallE = 0` this is trivial. Otherwise the base change of `smallE` is
`projectorNum`, which satisfies the identity by `projectorNum_mul_self`, and base change of
endomorphisms is an injective ring homomorphism (`AbelianVariety.baseChange_injective`, #764). -/
theorem smallE_mul_self {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    smallE qZ 𝒥Z W * smallE qZ 𝒥Z W = Nat.card (wImage 𝒢 hV p b n W) • smallE qZ 𝒥Z W := by
  by_cases h : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W
  · apply AbelianVariety.End.toHom_injective
    apply AbelianVariety.baseChange_injective (L := Ω)
    rw [← AbelianVariety.End.toHom_baseChange, ← AbelianVariety.End.toHom_baseChange, map_mul,
      map_nsmul, baseChange_smallE qZ 𝒥Z W h, projectorNum_mul_self]
  · have h0 : smallE qZ 𝒥Z W = 0 := by
      rw [smallE, dite_eq_right_of_eq_false (eq_false h)]
    rw [h0, mul_zero, smul_zero]

/-- **`a_n i_n = [|W|]`** on `B_n` (eq:smallE), from `smallE² = |W| smallE`, since `a_n` is
surjective and `i_n` is a closed immersion (`AbelianVariety.comp_eq_mulBy_of_mul_self`). -/
theorem imageIncl_imageProj {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    imageIncl qZ 𝒥Z W ≫ imageProj qZ 𝒥Z W =
      AbelianVariety.mulBy (imageAV qZ 𝒥Z W) (Nat.card (wImage 𝒢 hV p b n W)) :=
  AbelianVariety.comp_eq_mulBy_of_mul_self (imageProj_imageIncl qZ 𝒥Z W) (smallE_mul_self qZ 𝒥Z W)
    (surjective_imageProj qZ 𝒥Z W) (isClosedImmersion_imageIncl qZ 𝒥Z W)

omit [Fact p.Prime] in
/-- A `p`-adic Tate module has no `p`-torsion. -/
theorem tate_eq_zero_of_nsmul {A : Type*} [AddCommGroup A] {x : TauCeti.TateModule p A}
    (h : p • x = 0) : x = 0 := by
  apply TauCeti.TateModule.ext
  intro m
  rw [map_zero, ← TauCeti.TateModule.proj_succ x m]
  have h1 : TauCeti.TateModule.proj (m + 1) (p • x) = 0 := by rw [h, map_zero]
  rw [map_nsmul] at h1
  apply Subtype.ext
  rw [TauCeti.tateModuleTransition_apply]
  simpa using congrArg Subtype.val h1

/-- A `p`-adic Tate module has no `p`-power torsion. -/
theorem tate_eq_zero_of_pow_smul {A : Type*} [AddCommGroup A] {x : TauCeti.TateModule p A}
    (m : ℕ) (h : ((p : ℤ_[p]) ^ m) • x = 0) : x = 0 := by
  induction m with
  | zero => rwa [pow_zero, one_smul] at h
  | succ m ih =>
    apply ih
    apply tate_eq_zero_of_nsmul
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, ← pow_succ']
    exact h

/-- `L` is saturated in `T`: `T/L ⊆ U` has no `p`-power torsion. -/
theorem mem_connected_of_pow_smul {t : tate 𝒥 Ω p} (m : ℕ)
    (h : ((p : ℤ_[p]) ^ m) • t ∈ connected 𝒥 z 𝒢 hV p) : t ∈ connected 𝒥 z 𝒢 hV p := by
  have h' : 𝒢.jac.tateReduction hV p (((p : ℤ_[p]) ^ m) • t) = 0 := LinearMap.mem_ker.mp h
  rw [map_smul] at h'
  exact LinearMap.mem_ker.mpr (tate_eq_zero_of_pow_smul m h')

/-- **`|W| = p^f`** (eq:smallE, where `E = 1 − p^{-f} Σ_{w ∈ W} [p^{b-1} w]` for `W ⊆ L/pL` of
dimension `f`): for `1 ≤ b ≤ n` and `W ⊆ L`, the map `w ↦ p^{b-1} w` identifies `W/(W ∩ pL)`
with its image `wImage` in `T_{b,n}`; for `pL ⊆ W` this is `W/pL`. Its kernel is `W ∩ pL`: if
`p^{b-1} w = p^b l + p^n t`, then `p^n t ∈ L`, so `t ∈ L` because `T/L ⊆ U` has no torsion, and
`w = p (l + p^{n-b} t)` because `T` has no torsion. -/
theorem card_wImage {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (hWL : W ≤ connected 𝒥 z 𝒢 hV p) :
    Nat.card (wImage 𝒢 hV p b n W) =
      Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p).comap W.subtype) := by
  set L := connected 𝒥 z 𝒢 hV p
  set M := levelSubmodule 𝒥 z 𝒢 hV p b n
  let φ : W →ₗ[ℤ_[p]] levelQuot 𝒥 z 𝒢 hV p b n := M.mkQ ∘ₗ (((p : ℤ_[p]) ^ (b - 1)) • W.subtype)
  have hrange : LinearMap.range φ = wImage 𝒢 hV p b n W := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact Submodule.mem_map_of_mem (Submodule.smul_mem_pointwise_smul _ _ _ w.2)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact ⟨⟨w, hw⟩, rfl⟩
  have hb' : (p : ℤ_[p]) ^ (b - 1) * p = (p : ℤ_[p]) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have hker : LinearMap.ker φ = ((p : ℤ_[p]) • L).comap W.subtype := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    change Submodule.Quotient.mk (((p : ℤ_[p]) ^ (b - 1)) • (w : tate 𝒥 Ω p)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      obtain ⟨y, hy, y', hy', hyy⟩ := Submodule.mem_sup.mp h
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      obtain ⟨t, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy'
      have hwL : (w : tate 𝒥 Ω p) ∈ L := hWL w.2
      have htL : t ∈ L := by
        apply mem_connected_of_pow_smul n
        have : ((p : ℤ_[p]) ^ n) • t =
            ((p : ℤ_[p]) ^ (b - 1)) • (w : tate 𝒥 Ω p) - ((p : ℤ_[p]) ^ b) • l := by
          rw [← hyy, add_sub_cancel_left]
        rw [this]
        exact L.sub_mem (L.smul_mem _ hwL) (L.smul_mem _ hl)
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨l + ((p : ℤ_[p]) ^ (n - b)) • t, L.add_mem hl (L.smul_mem _ htL), ?_⟩
      have h0 : ((p : ℤ_[p]) ^ (b - 1)) •
          ((w : tate 𝒥 Ω p) - (p : ℤ_[p]) • (l + ((p : ℤ_[p]) ^ (n - b)) • t)) = 0 := by
        rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hb', ← pow_add,
          Nat.add_sub_cancel' hbn, ← hyy, sub_self]
      exact (sub_eq_zero.mp (tate_eq_zero_of_pow_smul (b - 1) h0)).symm
    · intro h
      obtain ⟨l, hl, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
      rw [← hw, smul_smul, hb']
      exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ hl)
  rw [← hrange, ← hker]
  exact Nat.card_congr φ.quotKerEquivRange.toEquiv.symm

end SplitLocal

end SectionConjecture
