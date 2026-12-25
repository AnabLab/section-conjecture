import SectionConjecture.PartI.LiftsTorsor

/-!
# Fibre products of quotients of a local cover (#1767)

Draft §4, splitlocal.tex l.50–63: `Z_n = C_b ×_{Y_b} Y_n`. The quotients `C_N / H` of
`LocalCoverQuotient.lean` are given by their universal properties for maps out of them. A fibre
product of such quotients is identified with a quotient by descent: the map to it from `C_N` is an
étale surjection, hence an effective epimorphism, and its kernel pair is computed on geometric
points.

* `exists_geometricPoint_of_isClosed`, `hom_ext_of_geometricPoints`,
  `surjective_of_geometricPoints`: for a field `k ⊆ Ω` with `Ω` algebraically closed, the closed
  points of a scheme locally of finite type over `k` come from `Ω`-points. So `Ω`-points detect
  equality of morphisms from reduced schemes to separated ones, and surjectivity of universally
  closed morphisms;
* `translatePoint_map`: `C_N → C_{N'}` maps `P + t` to the image of `P` plus `d t`;
* `CoverQuotient.isFinite_etale_surjective`: every quotient map `C_N → C_N / H` is a finite étale
  surjection;
* `isPullback_of_coverQuotient`: `C_N / H_Z = C_N / H_Y ×_{C_{N'} / H'_Y} C_{N'}` when
  `H_Y ∩ J[d](Ω) ⊆ H_Z` and `H'_Y ⊆ d H_Y`;
* `SplitLocal.map_torsionMap_subgroupOf`, `SplitLocal.mem_subgroupOf_levelSubmodule`: these two
  conditions for `Z_n`, `Y_n` and `Y_b`. The second is `L ∩ p^b T ⊆ p^b L`, since `T/L` is
  torsion free.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

/-! ### Geometric points of schemes of finite type over a field -/

section GeometricPoints

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

/-- The residue field of a closed point of a scheme locally of finite type over `k` embeds in
the algebraically closed field `Ω` over `k`: it is finite over `k`. -/
theorem exists_residueField_hom_of_isClosed {X : Scheme} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] {x : X} (hx : IsClosed {x}) :
    ∃ e : X.residueField x ⟶ CommRingCat.of Ω, Spec.map e ≫ X.fromSpecResidueField x ≫ s = sΩ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  let a := Spec.preimage (X.fromSpecResidueField x ≫ s)
  let : Algebra k (X.residueField x) := a.hom.toAlgebra
  have hfin : IsFinite (X.fromSpecResidueField x ≫ s) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have hi : Algebra.IsIntegral k (X.residueField x) := by
    rw [Algebra.isIntegral_def]
    change a.hom.IsIntegral
    rw [← IsIntegralHom.SpecMap_iff]
    simp only [a, Spec.map_preimage]
    infer_instance
  let e : X.residueField x →ₐ[k] Ω := IsAlgClosed.lift
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hj : j ≫ X.fromSpecResidueField x ≫ s = sΩ := by
    rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ s), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.comp_algebraMap)
  exact ⟨CommRingCat.ofHom e.toRingHom, hj⟩

/-- **Closed points are geometric**: a closed point of a scheme locally of finite type over `k`
is the image of an `Ω`-point over `k`. -/
theorem exists_geometricPoint_of_isClosed {X : Scheme} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] {x : X} (hx : IsClosed {x}) :
    ∃ y : Spec (.of Ω) ⟶ X, y ≫ s = sΩ ∧ y (IsLocalRing.closedPoint Ω) = x := by
  obtain ⟨e, he⟩ := exists_residueField_hom_of_isClosed (Ω := Ω) s hx
  exact ⟨Spec.map e ≫ X.fromSpecResidueField x, by rw [Category.assoc]; exact he,
    Scheme.fromSpecResidueField_apply x _⟩

/-- **Morphisms are determined by their geometric points**: two morphisms over `k` from a
reduced scheme locally of finite type over `k` to a separated scheme over `k` agree if they agree
on all `Ω`-points. -/
theorem hom_ext_of_geometricPoints {X Y : Scheme} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [IsReduced X] (t : Y ⟶ Spec (.of k)) [IsSeparated t] (u v : X ⟶ Y)
    (hu : u ≫ t = s) (hv : v ≫ t = s)
    (he : ∀ x : Spec (.of Ω) ⟶ X, x ≫ s = sΩ → x ≫ u = x ≫ v) : u = v := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  refine ext_of_fromSpecResidueField_eq u v t (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) (fun x hx ↦ ?_) (hu.trans hv.symm)
  obtain ⟨e, he'⟩ := exists_residueField_hom_of_isClosed (Ω := Ω) s hx
  rw [← cancel_epi (Spec.map e), ← Category.assoc, ← Category.assoc]
  exact he _ (by rw [Category.assoc]; exact he')

/-- **Surjectivity on geometric points**: a universally closed morphism to a scheme locally of
finite type over `k` is surjective if every `Ω`-point of the target lifts. The image is closed
and contains the closed points, which are dense since the target is a Jacobson space. -/
theorem surjective_of_geometricPoints {X Y : Scheme} (f : X ⟶ Y) [UniversallyClosed f]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (h : ∀ y : Spec (.of Ω) ⟶ Y, y ≫ s = sΩ → ∃ x : Spec (.of Ω) ⟶ X, x ≫ f = y) :
    Surjective f := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
  refine ⟨Set.range_eq_univ.mp (Set.univ_subset_iff.mp ?_)⟩
  rw [← closure_closedPoints]
  refine closure_minimal (fun y hy ↦ ?_) f.isClosedMap.isClosed_range
  obtain ⟨y', hy', rfl⟩ := exists_geometricPoint_of_isClosed (Ω := Ω) s hy
  obtain ⟨x, rfl⟩ := h y' hy'
  exact ⟨x (IsLocalRing.closedPoint Ω), (Scheme.Hom.comp_apply x f _).symm⟩

end GeometricPoints

/-! ### Fibre products of quotients -/

section Quotients

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

/-- Mapping the translate `P + t ∈ C_N(Ω)` to `C_{N'}`, `N = N' d`, gives the translate of the
image of `P` by `d t`. -/
theorem translatePoint_map {N N' d : ℕ} (h : N = N' * d) (P : SAV.spec k Ω ⟶ cover 𝒥 z N)
    (t : Torsion 𝒥 Ω N) :
    translatePoint P t ≫ map 𝒥 z h = translatePoint (P ≫ map 𝒥 z h) (torsionMap 𝒥 h t) := by
  refine hom_ext 𝒥 z ?_ ?_
  · simp only [Category.assoc, map_toCurve, translatePoint_toCurve]
  · rw [Category.assoc, map_toJac, ← Category.assoc, translatePoint_toJac, comp_mulMap,
      translatePoint_toJac, Category.assoc, map_toJac, ← Category.assoc, comp_mulMap,
      coe_torsionMap, pointMorph_nsmul, mul_pow]

/-- **The quotient maps are finite étale surjections**: for `char k = 0`, `Ω` algebraically
closed, `N > 0` and `H` stable under `Aut(Ω/k)`, every quotient `C_N → C_N / H` is finite, étale
and surjective, since it is isomorphic to the one of `exists_coverQuotient_with_kernelPair`. -/
theorem CoverQuotient.isFinite_etale_surjective [CharZero k] [IsAlgClosed Ω] {N : ℕ}
    (hN : 0 < N) {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H) (q : CoverQuotient 𝒥 z Ω N H) :
    IsFinite q.π.left ∧ Etale q.π.left ∧ Surjective q.π.left := by
  obtain ⟨_, _, _, _, q', hf, he, hs, _⟩ := exists_coverQuotient_with_kernelPair 𝒥 z hN H hH
  let f := q'.lift q.π q.invariant
  let g := q.lift q'.π q'.invariant
  have hf' : q'.π ≫ f = q.π := q'.π_lift _ _
  have hg' : q.π ≫ g = q'.π := q.π_lift _ _
  have hgf : g ≫ f = 𝟙 _ := q.hom_ext (by rw [reassoc_of% hg', hf', Category.comp_id])
  have hfg : f ≫ g = 𝟙 _ := q'.hom_ext (by rw [reassoc_of% hf', hg', Category.comp_id])
  have : IsIso f.left :=
    ⟨g.left, congrArg CommaMorphism.left hfg, congrArg CommaMorphism.left hgf⟩
  have hπ : q.π.left = q'.π.left ≫ f.left := by rw [← Over.comp_left, hf']
  rw [hπ]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Fibre products of quotients of a local cover** (splitlocal.tex l.50–63, where
`Z_n = C_b ×_{Y_b} Y_n`). Let `char k = 0`, `Ω` algebraically closed, `N = N' d > 0`, and let
`H_Z, H_Y ⊆ J[N](Ω)` and `H'_Y ⊆ J[N'](Ω)`, with `H_Y` and `H'_Y` stable under `Aut(Ω/k)`, such
that `H_Y ∩ J[d](Ω) ⊆ H_Z` and `H'_Y ⊆ d H_Y`. Let `f : C_N / H_Z → C_N / H_Y`,
`ρ : C_N / H_Z → C_{N'}` and `u : C_N / H_Y → C_{N'} / H'_Y` be compatible with the quotient maps
and with `C_N → C_{N'}`. Then `C_N / H_Z = C_N / H_Y ×_{C_{N'} / H'_Y} C_{N'}`.

Proof: let `P` be the fibre product and `ψ : C_N → P` the map with components `π_Y` and
`C_N → C_{N'}`. It is étale (`π_Y` is, and so is `P → C_N / H_Y`, a base change of `π'_Y`) and
proper. On `Ω`-points it is onto, since `H'_Y ⊆ d H_Y`, so it is surjective
(`surjective_of_geometricPoints`), hence an effective epimorphism. Two `Ω`-points of `C_N` with
the same image in `P` differ by some `t ∈ H_Y` with `d t = 0`, so `t ∈ H_Z`, and their images in
`C_N / H_Z` agree. The kernel pair of `ψ` is smooth over `k`, so `π_Z` coequalizes it
(`hom_ext_of_geometricPoints`) and descends along `ψ` to an inverse of `C_N / H_Z → P`. -/
theorem isPullback_of_coverQuotient [CharZero k] [IsAlgClosed Ω] {N N' d : ℕ} (hN : 0 < N)
    (h : N = N' * d) {HZ HY : AddSubgroup (Torsion 𝒥 Ω N)} {HY' : AddSubgroup (Torsion 𝒥 Ω N')}
    (hHY : ∀ σ : Ω ≃ₐ[k] Ω, HY.map (torsionGalois 𝒥 σ N) ≤ HY)
    (hHY' : ∀ σ : Ω ≃ₐ[k] Ω, HY'.map (torsionGalois 𝒥 σ N') ≤ HY')
    (hker : ∀ t ∈ HY, torsionMap 𝒥 h t = 0 → t ∈ HZ) (hsurj : HY' ≤ HY.map (torsionMap 𝒥 h))
    (qZ : CoverQuotient 𝒥 z Ω N HZ) (qY : CoverQuotient 𝒥 z Ω N HY)
    (qY' : CoverQuotient 𝒥 z Ω N' HY') {f : qZ.curve.toOver ⟶ qY.curve.toOver}
    (hf : qZ.π ≫ f = qY.π) {ρ : qZ.curve.toOver ⟶ cover 𝒥 z N'} (hρ : qZ.π ≫ ρ = map 𝒥 z h)
    {u : qY.curve.toOver ⟶ qY'.curve.toOver} (hu : qY.π ≫ u = map 𝒥 z h ≫ qY'.π) :
    IsPullback f ρ u qY'.π := by
  have hN' : 0 < N' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h, h0] at hN
  have hcomm : f ≫ u = ρ ≫ qY'.π := qZ.hom_ext (by rw [reassoc_of% hf, hu, reassoc_of% hρ])
  let P := pullback u qY'.π
  let φ : qZ.curve.toOver ⟶ P := pullback.lift f ρ hcomm
  let ψ : cover 𝒥 z N ⟶ P := qZ.π ≫ φ
  have hψ₁ : ψ ≫ pullback.fst u qY'.π = qY.π := by
    simp only [ψ, φ, Category.assoc, pullback.lift_fst, hf]
  have hψ₂ : ψ ≫ pullback.snd u qY'.π = map 𝒥 z h := by
    simp only [ψ, φ, Category.assoc, pullback.lift_snd, hρ]
  obtain ⟨hYf, hYe, -⟩ := qY.isFinite_etale_surjective hN hHY
  obtain ⟨hY'f, hY'e, -⟩ := qY'.isFinite_etale_surjective hN' hHY'
  -- `P → C_N / H_Y` is finite étale, as a base change of `π'_Y`.
  have hpb : IsPullback (pullback.fst u qY'.π).left (pullback.snd u qY'.π).left u.left
      qY'.π.left := (IsPullback.of_hasPullback u qY'.π).map (Over.forget _)
  have : Etale (pullback.fst u qY'.π).left := MorphismProperty.of_isPullback hpb.flip hY'e
  have : IsFinite (pullback.fst u qY'.π).left := MorphismProperty.of_isPullback hpb.flip hY'f
  have hψ₁' : ψ.left ≫ (pullback.fst u qY'.π).left = qY.π.left := by
    rw [← Over.comp_left, hψ₁]
  have : Etale ψ.left := by
    have : Etale (ψ.left ≫ (pullback.fst u qY'.π).left) := by rw [hψ₁']; exact hYe
    exact Etale.of_comp _ (pullback.fst u qY'.π).left
  have : IsProper ψ.left := by
    have : IsProper (ψ.left ≫ (pullback.fst u qY'.π).left) := by rw [hψ₁']; infer_instance
    exact IsProper.of_comp _ (pullback.fst u qY'.π).left
  have : LocallyOfFiniteType P.hom := by
    rw [← Over.w (pullback.fst u qY'.π)]
    infer_instance
  -- `ψ` is surjective: the `Ω`-points of `P` lift to `C_N`.
  have : Surjective ψ.left := by
    refine surjective_of_geometricPoints (Ω := Ω) ψ.left P.hom fun y hy ↦ ?_
    let Y : SAV.spec k Ω ⟶ P := Over.homMk y hy
    obtain ⟨x₁, hx₁⟩ := qY.exists_comp_π_eq hN hHY (Y ≫ pullback.fst u qY'.π)
    have hx₁' : (x₁ ≫ map 𝒥 z h) ≫ qY'.π = (Y ≫ pullback.snd u qY'.π) ≫ qY'.π := by
      rw [Category.assoc, ← hu, ← Category.assoc, hx₁, Category.assoc, Category.assoc,
        pullback.condition]
    obtain ⟨s, hs, hse⟩ := qY'.exists_translatePoint_eq hN' hHY' hx₁'
    obtain ⟨t, ht, rfl⟩ := AddSubgroup.mem_map.mp (hsurj hs)
    have hY : translatePoint x₁ t ≫ ψ = Y := by
      apply pullback.hom_ext
      · rw [Category.assoc, hψ₁, qY.translatePoint_comp_π _ ht, hx₁]
      · rw [Category.assoc, hψ₂, translatePoint_map, hse]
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
    have h0 : torsionMap 𝒥 h t = 0 := by
      have hm : translatePoint P₁ t ≫ map 𝒥 z h = P₁ ≫ map 𝒥 z h := by
        rw [ht₂, ← hψ₂, reassoc_of% h12]
      rw [translatePoint_map] at hm
      exact translatePoint_injective _ (hm.trans (translatePoint_zero _).symm)
    have hZ := qZ.translatePoint_comp_π P₁ (hker t ht h0)
    rw [ht₂] at hZ
    have hZ' := congrArg CommaMorphism.left hZ
    simp only [P₁, P₂, Over.comp_left, Over.homMk_left, Category.assoc] at hZ'
    exact hZ'.symm
  -- Descend `π_Z` along `ψ` to an inverse of `φ`.
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair ψ.left
    (IsKernelPair.of_hasPullback ψ.left) qZ.π.left hab
  have hgw : g ≫ qZ.curve.toOver.hom = P.hom := by
    rw [← cancel_epi ψ.left, ← Category.assoc, hg, Over.w qZ.π, Over.w ψ]
  let G : P ⟶ qZ.curve.toOver := Over.homMk g hgw
  have hψG : ψ ≫ G = qZ.π := Over.OverMorphism.ext hg
  have hφG : φ ≫ G = 𝟙 _ := qZ.hom_ext (by rw [← Category.assoc, hψG, Category.comp_id])
  have hGφ : G ≫ φ = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.id_left, ← cancel_epi ψ.left, ← Category.assoc]
    change (ψ.left ≫ g) ≫ φ.left = ψ.left ≫ 𝟙 _
    rw [hg, Category.comp_id, ← Over.comp_left]
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ ⟨φ, G, hφG, hGφ⟩ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

end Quotients

end SectionConjecture.LocalCover

namespace SectionConjecture.SplitLocal

open LocalCover

/-! ### The levels of `L` -/

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω]
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

/-- Multiplication by `p^{n-b}` maps the image of `M ⊆ T` in `J[p^n](Ω)` onto its image in
`J[p^b](Ω)`. -/
theorem map_torsionMap_subgroupOf {b n : ℕ} (hbn : b ≤ n) (M : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    (subgroupOf 𝒥 p M n).map (torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm) = subgroupOf 𝒥 p M b := by
  have he : (torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm).comp (torsionPoint 𝒥 p n) =
      torsionPoint (Ω := Ω) 𝒥 p b := by
    ext t
    rw [AddMonoidHom.comp_apply, coe_torsionMap]
    exact (TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul t hbn).symm
  rw [subgroupOf, subgroupOf, AddSubgroup.map_map, he]

/-- **`L ∩ p^b T ⊆ p^b L`** (splitlocal.tex l.52–55, the draft's
`T_{b,n} ≃ T_b ×_{U/p^bU} U/p^nU`), in `J[p^n](Ω)`: an element `t` of the image of `L` with
`p^{n-b} t = 0` lies in the image of `p^b L + p^n T`. Write `t = l mod p^n` with `l ∈ L`. Then
`l mod p^b = 0`, so `l = p^b w`, and `w ∈ L` since `T/L = U` is torsion free. -/
theorem mem_subgroupOf_levelSubmodule {b n : ℕ} (hbn : b ≤ n) {t : Torsion 𝒥 Ω (p ^ n)}
    (ht : t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n)
    (h0 : torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm t = 0) :
    t ∈ subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n := by
  obtain ⟨l, hl, rfl⟩ := ht
  have hb : TauCeti.TateModule.proj b l = 0 := by
    apply Subtype.ext
    have h0' := congrArg Subtype.val h0
    rw [coe_torsionMap] at h0'
    rw [TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul l hbn]
    exact h0'
  obtain ⟨w, rfl⟩ := exists_eq_pow_smul_of_proj_eq_zero hb
  have hp : ((p : ℤ_[p]) ^ b) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hw : w ∈ connected 𝒥 z 𝒢 hV p := by
    refine LinearMap.mem_ker.mpr (TateModuleTorsionFree.eq_zero_of_smul_eq_zero hp ?_)
    rw [← map_smul]
    exact LinearMap.mem_ker.mp hl
  exact ⟨_, Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul w _ _ hw), rfl⟩

end SectionConjecture.SplitLocal
