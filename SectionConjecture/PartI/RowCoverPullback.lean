import SectionConjecture.PartI.QuotientInvariance
import SectionConjecture.PartI.QuotientPullback
import SectionConjecture.PartI.SplitIsogeny

/-!
# Fibre products over `X` of quotients of a local cover (#1978)

Draft §4, splitlocal.tex l.104–113: `D_{χ,n} = D_χ ×_X Y_n`. As in `QuotientPullback.lean`, the
fibre product is identified with a quotient of `C_n` by descent along the étale surjection from
`C_n`; its kernel pair is computed on geometric points.

* `formallyUnramified_of_comp_etale`: if `f` is a quasi-compact étale surjection and `f ≫ g` is
  étale, then `g` is formally unramified (its diagonal is an open immersion by fpqc descent);
* `CoverQuotient.formallyUnramified_toCurve`: so `C_N / H → X_k` is formally unramified;
* `exists_translatePoint_of_comp_toCurve_eq`: two `Ω`-points of `C_N` over one point of `X`
  differ by a translation by `J[N](Ω)`;
* `isPullback_toCurve_of_coverQuotient`: `C_N / H_Z = C_N / H_Y ×_X C_{N'} / H'` for `N = N' d`
  when `H_Y ∩ d⁻¹ H' ⊆ H_Z` and `d H_Y + H' = J[N'](Ω)`;
* `CoverQuotient.map_torsionGalois_le`: a quotient `C_N / H` over `k` exists only for `H` stable
  under `Aut(Ω/k)`;
* `SplitIsog.exists_eq_pow_smul_of_mem_wSel_of_le`, `SplitIsog.exists_rowChar_eq_one`: a selected
  row takes the value `1` on `L`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace SectionConjecture.LocalCover

/-! ### Formally unramified morphisms out of étale covers -/

/-- If `f : X → Y` is a quasi-compact étale surjection and `f ≫ g` is étale, then `g` is formally
unramified. The base change of the diagonal `Y → Y ×_Z Y` along the fpqc cover
`X ×_Z X → Y ×_Z Y` is `X ×_Y X → X ×_Z X`, an étale monomorphism, hence an open immersion; open
immersions descend along fpqc covers. -/
theorem formallyUnramified_of_comp_etale {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f]
    [Surjective f] [QuasiCompact f] [Etale (f ≫ g)] : FormallyUnramified g := by
  let j := pullback.map f f (f ≫ g) (f ≫ g) (𝟙 X) (𝟙 X) g (by simp) (by simp)
  let F := pullback.map (f ≫ g) (f ≫ g) g g f f (𝟙 Z) (by simp) (by simp)
  have hsq : IsPullback (pullback.fst f f ≫ f) j (pullback.diagonal g) F :=
    pullback_map_diagonal_isPullback f f g
  have hj₁ : j ≫ pullback.fst (f ≫ g) (f ≫ g) = pullback.fst f f := by
    simp only [j, pullback.map]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hj₂ : j ≫ pullback.snd (f ≫ g) (f ≫ g) = pullback.snd f f := by
    simp only [j, pullback.map]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : Etale j := by
    have : Etale (j ≫ pullback.fst (f ≫ g) (f ≫ g)) := by
      rw [hj₁]
      infer_instance
    exact Etale.of_comp j (pullback.fst (f ≫ g) (f ≫ g))
  have : Mono j := ⟨fun a b h ↦ pullback.hom_ext
    (by rw [← hj₁, reassoc_of% h])
    (by rw [← hj₂, reassoc_of% h])⟩
  have : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    ⟨fun _ _ hf hg ↦ ⟨hg.1.comp hf.1⟩⟩
  have hF : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u}) F :=
    ⟨⟨MorphismProperty.pullbackMap (P := @Surjective.{u}) ‹Surjective f› ‹Surjective f› rfl rfl,
      MorphismProperty.pullbackMap (P := @Flat.{u}) (inferInstanceAs (Flat f))
        (inferInstanceAs (Flat f)) rfl rfl⟩,
      MorphismProperty.pullbackMap (P := @QuasiCompact.{u}) ‹QuasiCompact f› ‹QuasiCompact f›
        rfl rfl⟩
  have : IsOpenImmersion (pullback.diagonal g) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion) hsq.flip hF ‹_›
  infer_instance

section Quotients

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

/-- **`C_N / H → X_k` is formally unramified**, for `char k = 0`, `Ω` algebraically closed,
`N > 0` and `H` stable under `Aut(Ω/k)`: `C_N → C_N / H` is a finite étale surjection and
`C_N → X_k` is étale. -/
theorem CoverQuotient.formallyUnramified_toCurve [CharZero k] [IsAlgClosed Ω] {N : ℕ}
    (hN : 0 < N) {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H) (q : CoverQuotient 𝒥 z Ω N H) :
    FormallyUnramified q.toCurve.left := by
  obtain ⟨_, _, _⟩ := q.isFinite_etale_surjective hN hH
  have : Etale (LocalCover.toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : Etale (q.π.left ≫ q.toCurve.left) := by
    rw [← Over.comp_left, q.π_toCurve]
    infer_instance
  exact formallyUnramified_of_comp_etale q.π.left q.toCurve.left

/-- Two points of `C_N` over the same point of `X` differ by a translation by an element of
`J[N](Ω)`. -/
theorem exists_translatePoint_of_comp_toCurve_eq {N : ℕ} {P₁ P₂ : SAV.spec k Ω ⟶ cover 𝒥 z N}
    (hP : P₁ ≫ toCurve 𝒥 z N = P₂ ≫ toCurve 𝒥 z N) :
    ∃ t : Torsion 𝒥 Ω N, translatePoint P₁ t = P₂ := by
  let w := (P₁ ≫ toJac 𝒥 z N)⁻¹ * (P₂ ≫ toJac 𝒥 z N)
  have hJ : (P₁ ≫ toJac 𝒥 z N) ^ N = (P₂ ≫ toJac 𝒥 z N) ^ N := by
    rw [← comp_mulMap, ← comp_mulMap, Category.assoc, Category.assoc, ← toCurve_abelEmbedding,
      ← Category.assoc, hP, Category.assoc]
  have hw : w ^ N = 1 := by
    rw [mul_pow, inv_pow, hJ, inv_mul_cancel]
  obtain ⟨t₀, ht₀⟩ := pointMorph_surjective 𝒥 k w
  have hd : N • t₀ = 0 := by
    apply pointMorph_injective 𝒥 k
    rw [pointMorph_nsmul, ht₀, hw, pointMorph_zero]
  refine ⟨⟨t₀, AddSubgroup.torsionBy.nsmul_iff.mpr hd⟩, hom_ext 𝒥 z ?_ ?_⟩
  · rw [translatePoint_toCurve, hP]
  · rw [translatePoint_toJac]
    change _ * pointMorph 𝒥 k t₀ = _
    rw [ht₀, mul_inv_cancel_left]

/-- **Fibre products over `X` of quotients of a local cover** (splitlocal.tex l.104–113, where
`D_{χ,n} = D_χ ×_X Y_n`). Let `char k = 0`, `Ω` algebraically closed, `N = N' d > 0`, and let
`H_Z, H_Y ⊆ J[N](Ω)` and `H' ⊆ J[N'](Ω)`, with `H_Y` and `H'` stable under `Aut(Ω/k)`, such that
`t ∈ H_Z` for every `t ∈ H_Y` with `d t ∈ H'`, and `d H_Y + H' = J[N'](Ω)`. Let
`f : C_N / H_Z → C_N / H_Y` and `g : C_N / H_Z → C_{N'} / H'` be compatible with the quotient maps
and with `C_N → C_{N'}`. Then `C_N / H_Z = C_N / H_Y ×_X C_{N'} / H'`.

Proof: let `P` be the fibre product and `ψ : C_N → P` the map with components `π_Y` and
`C_N → C_{N'} → C_{N'} / H'`. It is étale, as `π_Y` is and `P → C_N / H_Y` is a base change of the
formally unramified `C_{N'} / H' → X`, and proper. On `Ω`-points it is onto: points of `C_{N'}`
over one point of `X` differ by `J[N'](Ω) = d H_Y + H'`. So it is surjective, hence an effective
epimorphism. Two `Ω`-points of `C_N` with the same image in `P` differ by some `t ∈ H_Y` with
`d t ∈ H'`, so `t ∈ H_Z`, and their images in `C_N / H_Z` agree. The kernel pair of `ψ` is smooth
over `k`, so `π_Z` coequalizes it and descends along `ψ` to an inverse of `C_N / H_Z → P`. -/
theorem isPullback_toCurve_of_coverQuotient [CharZero k] [IsAlgClosed Ω] {N N' d : ℕ}
    (hN : 0 < N) (h : N = N' * d) {HZ HY : AddSubgroup (Torsion 𝒥 Ω N)}
    {H' : AddSubgroup (Torsion 𝒥 Ω N')}
    (hHY : ∀ σ : Ω ≃ₐ[k] Ω, HY.map (torsionGalois 𝒥 σ N) ≤ HY)
    (hH' : ∀ σ : Ω ≃ₐ[k] Ω, H'.map (torsionGalois 𝒥 σ N') ≤ H')
    (hker : ∀ t ∈ HY, torsionMap 𝒥 h t ∈ H' → t ∈ HZ)
    (hsurj : ∀ s : Torsion 𝒥 Ω N', ∃ t ∈ HY, s - torsionMap 𝒥 h t ∈ H')
    (qZ : CoverQuotient 𝒥 z Ω N HZ) (qY : CoverQuotient 𝒥 z Ω N HY)
    (q' : CoverQuotient 𝒥 z Ω N' H') {f : qZ.curve.toOver ⟶ qY.curve.toOver}
    (hf : qZ.π ≫ f = qY.π) {g : qZ.curve.toOver ⟶ q'.curve.toOver}
    (hg : qZ.π ≫ g = map 𝒥 z h ≫ q'.π) :
    IsPullback f g qY.toCurve q'.toCurve := by
  have hN' : 0 < N' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h, h0] at hN
  have hcomm : f ≫ qY.toCurve = g ≫ q'.toCurve := qZ.hom_ext (by
    rw [reassoc_of% hf, reassoc_of% hg, CoverQuotient.π_toCurve, CoverQuotient.π_toCurve,
      map_toCurve])
  let P := pullback qY.toCurve q'.toCurve
  let φ : qZ.curve.toOver ⟶ P := pullback.lift f g hcomm
  let ψ : cover 𝒥 z N ⟶ P := qZ.π ≫ φ
  have hψ₁ : ψ ≫ pullback.fst qY.toCurve q'.toCurve = qY.π := by
    simp only [ψ, φ, Category.assoc, pullback.lift_fst, hf]
  have hψ₂ : ψ ≫ pullback.snd qY.toCurve q'.toCurve = map 𝒥 z h ≫ q'.π := by
    simp only [ψ, φ, Category.assoc, pullback.lift_snd, hg]
  obtain ⟨hYf, hYe, -⟩ := qY.isFinite_etale_surjective hN hHY
  -- `P → C_N / H_Y` is a base change of `C_{N'} / H' → X`.
  have hpb : IsPullback (pullback.fst qY.toCurve q'.toCurve).left
      (pullback.snd qY.toCurve q'.toCurve).left qY.toCurve.left q'.toCurve.left :=
    (IsPullback.of_hasPullback qY.toCurve q'.toCurve).map (Over.forget _)
  have : FormallyUnramified q'.toCurve.left := q'.formallyUnramified_toCurve hN' hH'
  have : LocallyOfFiniteType q'.toCurve.left := by
    have : LocallyOfFiniteType (q'.toCurve.left ≫ (X.baseChange k).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (X.baseChange k).hom
  have : IsSeparated q'.toCurve.left := by
    have : IsSeparated (q'.toCurve.left ≫ (X.baseChange k).hom) := by
      rw [Over.w]
      infer_instance
    exact IsSeparated.of_comp _ (X.baseChange k).hom
  have : FormallyUnramified (pullback.fst qY.toCurve q'.toCurve).left :=
    MorphismProperty.of_isPullback hpb.flip ‹_›
  have : LocallyOfFiniteType (pullback.fst qY.toCurve q'.toCurve).left :=
    MorphismProperty.of_isPullback hpb.flip ‹_›
  have : IsSeparated (pullback.fst qY.toCurve q'.toCurve).left :=
    MorphismProperty.of_isPullback hpb.flip ‹_›
  have hψ₁' : ψ.left ≫ (pullback.fst qY.toCurve q'.toCurve).left = qY.π.left := by
    rw [← Over.comp_left, hψ₁]
  have : Etale ψ.left := by
    have : Etale (ψ.left ≫ (pullback.fst qY.toCurve q'.toCurve).left) := by
      rw [hψ₁']
      exact hYe
    exact Etale.of_comp _ (pullback.fst qY.toCurve q'.toCurve).left
  have : IsProper ψ.left := by
    have : IsProper (ψ.left ≫ (pullback.fst qY.toCurve q'.toCurve).left) := by
      rw [hψ₁']
      infer_instance
    exact IsProper.of_comp _ (pullback.fst qY.toCurve q'.toCurve).left
  have : LocallyOfFiniteType P.hom := by
    rw [← Over.w (pullback.fst qY.toCurve q'.toCurve)]
    infer_instance
  -- `ψ` is surjective: the `Ω`-points of `P` lift to `C_N`.
  have : Surjective ψ.left := by
    refine surjective_of_geometricPoints (Ω := Ω) ψ.left P.hom fun y hy ↦ ?_
    let Y : SAV.spec k Ω ⟶ P := Over.homMk y hy
    obtain ⟨x₁, hx₁⟩ := qY.exists_comp_π_eq hN hHY (Y ≫ pullback.fst qY.toCurve q'.toCurve)
    obtain ⟨x', hx'⟩ := q'.exists_comp_π_eq hN' hH' (Y ≫ pullback.snd qY.toCurve q'.toCurve)
    have hx : (x₁ ≫ map 𝒥 z h) ≫ toCurve 𝒥 z N' = x' ≫ toCurve 𝒥 z N' := by
      rw [Category.assoc, map_toCurve, ← qY.π_toCurve, ← q'.π_toCurve, reassoc_of% hx₁,
        reassoc_of% hx', pullback.condition]
    obtain ⟨s, hs⟩ := exists_translatePoint_of_comp_toCurve_eq hx
    obtain ⟨t, ht, hst⟩ := hsurj s
    have hY : translatePoint x₁ t ≫ ψ = Y := by
      apply pullback.hom_ext
      · rw [Category.assoc, hψ₁, qY.translatePoint_comp_π _ ht, hx₁]
      · rw [Category.assoc, hψ₂, ← Category.assoc, translatePoint_map, ← hx', ← hs,
          show s = torsionMap 𝒥 h t + (s - torsionMap 𝒥 h t) by abel,
          ← translatePoint_translatePoint, q'.translatePoint_comp_π _ hst]
    exact ⟨(translatePoint x₁ t).left, by rw [← Over.comp_left, hY]; rfl⟩
  -- The kernel pair of `ψ` is smooth over `k`, hence reduced.
  have : Etale (toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : Smooth (X.baseChange k).hom := (X.baseChangeModel k).smooth
  have : Smooth (cover 𝒥 z N).hom := by
    rw [← toCurve_left_comp]
    infer_instance
  let a := pullback.fst ψ.left ψ.left
  let b := pullback.snd ψ.left ψ.left
  have : Etale b := MorphismProperty.of_isPullback (IsPullback.of_hasPullback ψ.left ψ.left) ‹_›
  have : IsReduced (pullback ψ.left ψ.left) :=
    OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothComponents.Construction.smooth_scheme_reduced
      (b ≫ (cover 𝒥 z N).hom)
  have hw : a ≫ (cover 𝒥 z N).hom = b ≫ (cover 𝒥 z N).hom := by
    rw [← Over.w ψ, ← Category.assoc, pullback.condition, Category.assoc]
  -- `π_Z` coequalizes the kernel pair of `ψ`, by the group theory on `Ω`-points.
  have hab : a ≫ qZ.π.left = b ≫ qZ.π.left := by
    refine hom_ext_of_geometricPoints (Ω := Ω) (b ≫ (cover 𝒥 z N).hom) qZ.curve.toOver.hom
      _ _ (by rw [Category.assoc, Over.w qZ.π, hw]) (by rw [Category.assoc, Over.w qZ.π])
      fun x hx ↦ ?_
    let P₁ : SAV.spec k Ω ⟶ cover 𝒥 z N :=
      Over.homMk (x ≫ a) (by rw [Category.assoc, hw, ← Category.assoc]; exact hx)
    let P₂ : SAV.spec k Ω ⟶ cover 𝒥 z N :=
      Over.homMk (x ≫ b) (by rw [Category.assoc]; exact hx)
    have h12 : P₁ ≫ ψ = P₂ ≫ ψ := by
      apply Over.OverMorphism.ext
      simp only [P₁, P₂, Over.comp_left, Over.homMk_left, Category.assoc]
      exact congrArg (x ≫ ·) (pullback.condition : a ≫ ψ.left = b ≫ ψ.left)
    obtain ⟨t, ht, ht₂⟩ := qY.exists_translatePoint_eq hN hHY (P := P₁) (P' := P₂)
      (by rw [← hψ₁, reassoc_of% h12])
    have hm : (P₁ ≫ map 𝒥 z h) ≫ q'.π = (P₂ ≫ map 𝒥 z h) ≫ q'.π := by
      rw [Category.assoc, Category.assoc, ← hψ₂, reassoc_of% h12]
    obtain ⟨s, hs, hs₂⟩ := q'.exists_translatePoint_eq hN' hH' hm
    have hts : s = torsionMap 𝒥 h t := by
      apply translatePoint_injective (P₁ ≫ map 𝒥 z h)
      rw [hs₂, ← ht₂, translatePoint_map]
    have hZ := qZ.translatePoint_comp_π P₁ (hker t ht (hts ▸ hs))
    rw [ht₂] at hZ
    have hZ' := congrArg CommaMorphism.left hZ
    simp only [P₁, P₂, Over.comp_left, Over.homMk_left, Category.assoc] at hZ'
    exact hZ'.symm
  -- Descend `π_Z` along `ψ` to an inverse of `φ`.
  obtain ⟨G, hG⟩ := IsRegularEpi.exists_of_isKernelPair ψ.left
    (IsKernelPair.of_hasPullback ψ.left) qZ.π.left hab
  have hGw : G ≫ qZ.curve.toOver.hom = P.hom := by
    rw [← cancel_epi ψ.left, ← Category.assoc, hG, Over.w qZ.π, Over.w ψ]
  let G' : P ⟶ qZ.curve.toOver := Over.homMk G hGw
  have hψG : ψ ≫ G' = qZ.π := Over.OverMorphism.ext hG
  have hφG : φ ≫ G' = 𝟙 _ := qZ.hom_ext (by rw [← Category.assoc, hψG, Category.comp_id])
  have hGφ : G' ≫ φ = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.id_left, ← cancel_epi ψ.left, ← Category.assoc]
    change (ψ.left ≫ G) ≫ φ.left = ψ.left ≫ 𝟙 _
    rw [hG, Category.comp_id, ← Over.comp_left]
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ ⟨φ, G', hφG, hGφ⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- **A quotient of `C_N` over `k` exists only by a subgroup stable under `Aut(Ω/k)`**
(splitlocal.tex l.21–33 and l.98–106, where `C_N / H` is a cover over `k` because `H` is Galois
stable). Let `char k = 0`, `Ω` algebraically closed, `N > 0` and `H ⊆ J[N](Ω)`. If `C_N / H`
exists (as a `CoverQuotient`), then `σ H ⊆ H` for every `σ ∈ Aut(Ω/k)`.

Proof: `π_Ω` is the base change of `π : C_N → C_N / H`, so it commutes with the action of `σ` on
the second factor of `(C_N)_Ω = C_N ×_k Ω`. That action conjugates the translation by `t` into the
translation by `σ t`, so `π_Ω` is invariant under the group `H̃` generated by the `σ H`. The
finite group `H` acts freely on the projective curve `(C_N)_Ω`, so the quotient
`(C_N)_Ω → (C_N)_Ω / H` exists over `Ω`, and its fibres over `Ω`-points are the `H`-orbits
(D. Mumford, *Abelian Varieties*, 1970, §7, Theorem; SGA 1, Exposé V, Proposition 1.8). By
`descΩ` it factors through `π_Ω`, so it is `H̃`-invariant, and freeness gives `H̃ ⊆ H`.
Proof: from `CoverQuotient.invariant_torsionGalois` and
`CoverQuotient.translateT_comp_eq_self_iff`. -/
theorem CoverQuotient.map_torsionGalois_le [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H) (σ : Ω ≃ₐ[k] Ω) :
    H.map (torsionGalois 𝒥 σ N) ≤ H := by
  rintro _ ⟨t, ht, rfl⟩
  exact (q.translateT_comp_eq_self_iff hN _).mp (q.invariant_torsionGalois σ ht)

end Quotients

end SectionConjecture.LocalCover

namespace SectionConjecture.SplitIsog

open LocalCover SplitLocal

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- The elements of `W' = p^{b-1} W ∩ A` are `p^{b-1}`-multiples in `A = L/p^bL`, for any
`W ⊆ T` and `1 ≤ b ≤ n`. If `p^{b-1} w ≡ l` modulo `p^b L + p^n T`, with `l ∈ L`, then
`y = w - p^{n-b+1} v ∈ L` for the `p^n T`-component `p^n v`, since `T/L` is torsion free, and
`p^{b-1} w ≡ p^{b-1} y`. -/
theorem exists_eq_pow_smul_of_mem_wSel_of_le (hb : 1 ≤ b) (hbn : b ≤ n)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} {x : connQuot 𝒢 hV p b n}
    (hx : x ∈ wSel 𝒢 hV p b n W) : ∃ a, x = p ^ (b - 1) • a := by
  obtain ⟨_, hy, hyx⟩ := hx
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨l₀, hl₀, hl₀x⟩ := x.2
  have hmem : ((p : ℤ_[p]) ^ (b - 1)) • w - l₀ ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := by
    rw [← Submodule.Quotient.eq]
    exact hyx.trans hl₀x.symm
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨l', hl', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
  obtain ⟨v', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  have hpn : ((p : ℤ_[p]) ^ n) = (p : ℤ_[p]) ^ (b - 1) * (p : ℤ_[p]) ^ (n - b + 1) := by
    rw [← pow_add]
    congr 1
    omega
  set y := w - ((p : ℤ_[p]) ^ (n - b + 1)) • v' with hy_def
  have key : ((p : ℤ_[p]) ^ (b - 1)) • w =
      ((p : ℤ_[p]) ^ b) • l' + ((p : ℤ_[p]) ^ n) • v' + l₀ := by
    rw [huv]
    abel
  have hpy : ((p : ℤ_[p]) ^ (b - 1)) • y = l₀ + ((p : ℤ_[p]) ^ b) • l' := by
    rw [hy_def, smul_sub, smul_smul, ← hpn, key]
    abel
  have hyL : y ∈ connected 𝒥 z 𝒢 hV p := by
    refine mem_connected_of_pow_smul (b - 1) ?_
    rw [hpy]
    exact (connected 𝒥 z 𝒢 hV p).add_mem hl₀ ((connected 𝒥 z 𝒢 hV p).smul_mem _ hl')
  refine ⟨⟨Submodule.Quotient.mk y, y, hyL, rfl⟩, Subtype.ext ?_⟩
  change (x : levelQuot 𝒥 z 𝒢 hV p b n) = p ^ (b - 1) • Submodule.Quotient.mk y
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, ← Submodule.Quotient.mk_smul, ← hl₀x,
    Submodule.mkQ_apply, hpy]
  refine (Submodule.Quotient.eq _).mpr ?_
  rw [sub_add_cancel_left]
  exact neg_mem (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ hl'))

/-- **A selected row takes the value `1` on `L`** (splitlocal.tex l.108–110: "the first coordinate
is still onto on `L`"): if the row `χ` of `A = L/p^bL` is nonzero on `W' = p^{b-1} W`, for
`b ≤ n`, then `χ (l mod p^b L + p^n T) = 1` for some `l ∈ L`. -/
theorem exists_rowChar_eq_one (hbn : b ≤ n) {W : Submodule ℤ_[p] (tate 𝒥 Ω p)}
    {χ : Row 𝒢 hV p b n} (hsel : RowCharacters.IsSelected (wSel 𝒢 hV p b n W) χ) :
    ∃ l : connected 𝒥 z 𝒢 hV p,
      χ ⟨(levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ l, Submodule.mem_map_of_mem l.2⟩ = 1 := by
  have hb : 1 ≤ b := by
    by_contra h0
    obtain ⟨w, -, hw⟩ := hsel
    have : b = 0 := by omega
    subst this
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact hw (Subsingleton.elim _ _)
  obtain ⟨a₀, ha₀⟩ := RowCharacters.exists_eq_one hb
    (fun w hw ↦ exists_eq_pow_smul_of_mem_wSel_of_le hb hbn hw) hsel
  obtain ⟨l, hl, hla⟩ := a₀.2
  refine ⟨⟨l, hl⟩, ?_⟩
  rw [← ha₀]
  exact congrArg χ (Subtype.ext hla)

end SectionConjecture.SplitIsog
