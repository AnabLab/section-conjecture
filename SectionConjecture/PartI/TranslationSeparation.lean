import SectionConjecture.PartI.LocalCoverKernel
import SectionConjecture.Standard.AbelianQuotient
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# The translations fixing an invariant morphism (#1547)

For `CoverQuotient.mem_of_deck_eq_one` (#868, item 5; splitlocal.tex l.110–113). Over an
algebraically closed field `Ω` of characteristic `0`, every subgroup `H ⊆ J[N](Ω)` is the group of
the translations of `(C_N)_Ω` that fix one `H`-invariant morphism: the Jacobian coordinate
`(C_N)_Ω → (J_k)_Ω` followed by the quotient of `(J_k)_Ω` by the finite étale subgroup scheme
whose `Ω`-points are `H` (`Standard.exists_abelianVariety_quotient`). Over `Ω` no Galois stability
of `H` is needed.

* `translateT_map_toJac`: on the Jacobian coordinate, the translation by `t` is the
  multiplication by the point `t`;
* `exists_translateT_comp_eq_self_iff`: the morphism fixed exactly by the translations by `H`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

section Injective

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)

/-- `pointMorph : J(Ω) → Hom_k(Spec Ω, J_k)` is injective. -/
private theorem pointMorph_injective_aux :
    Function.Injective
      (pointMorph 𝒥 k : (ofTC 𝒥.J).Point Ω → (SAV.spec k Ω ⟶ (jac 𝒥 k).toOver)) := by
  intro s t h
  have h' := congrArg (fun m ↦ (homEquivMul (SAV.spec k Ω) 𝒥.J.toOver m).left) h
  simp only [pointMorph, MulEquiv.apply_symm_apply] at h'
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  simp only [specTower, ptHom, Over.comp_left, Over.homMk_left, Category.id_comp] at h'
  exact h'

end Injective

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

local notation "sΩ" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))

/-- The adjunction `Over.map ⊣ Over.pullback` on underlying schemes. -/
private theorem homEquiv_symm_left {W : Over (Spec (.of Ω))} {V : Over (Spec (.of k))}
    (a : W ⟶ (baseChangeOver k Ω).obj V) :
    (((Over.mapPullbackAdj sΩ).homEquiv W V).symm a).left = a.left ≫ pullback.fst _ _ := by
  rw [Adjunction.homEquiv_counit]
  simp [Over.mapPullbackAdj]

variable (Ω) in
/-- The structure morphism of `SAV.spec Ω Ω` is the identity: the condition for `unitSpecΩ`. It is
stated with `Spec Ω` as source, so that checking it does not make the kernel compare the unit of
`Over (Spec Ω)` with `SAV.spec Ω Ω`, which is slow. -/
private theorem unitSpecΩ_w : 𝟙 (Spec (.of Ω)) ≫ (SAV.spec Ω Ω).hom = 𝟙 (Spec (.of Ω)) :=
  (Category.id_comp _).trans (Spec.map_id _)

variable (Ω) in
/-- The unit over `Ω`, as `Spec Ω` over `Ω`. -/
private def unitSpecΩ : 𝟙_ (Over (Spec (.of Ω))) ⟶ SAV.spec Ω Ω :=
  Over.homMk (𝟙 _) (unitSpecΩ_w Ω)

private theorem toUnit_unitSpecΩ : toUnit (SAV.spec Ω Ω) ≫ unitSpecΩ Ω = 𝟙 _ := by
  ext
  simp [unitSpecΩ]

/-- Precomposition with a split epimorphism detects the morphisms equal to `1`. -/
private theorem comp_eq_one_iff_of_section {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {A B M : C} [MonObj M] (e : A ⟶ B) (s : B ⟶ A)
    (hs : s ≫ e = 𝟙 B) (g : B ⟶ M) : e ≫ g = 1 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, MonObj.comp_one]⟩
  rw [← Category.id_comp g, ← hs, Category.assoc, h, MonObj.comp_one]

/-- **The Jacobian coordinate of a translate**: on `(C_N)_Ω → (J_k)_Ω`, the translation by
`t ∈ J[N](Ω)` is the multiplication by the point `t`. -/
theorem translateT_map_toJac {N : ℕ} (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω).map (toJac 𝒥 z N) =
      (baseChangeOver k Ω).map (toJac 𝒥 z N) *
        (toUnit _ ≫ pointOfSpec (pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω))) := by
  apply (homEquivMul ((baseChangeOver k Ω).obj (cover 𝒥 z N)) (jac 𝒥 k).toOver).injective
  rw [_root_.map_mul]
  simp only [homEquivMul_apply]
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    homEquiv_symm_pointOfSpec]
  have h1 : ((Over.mapPullbackAdj sΩ).homEquiv _ _).symm
      ((baseChangeOver k Ω).map (toJac 𝒥 z N)) = fstΩ 𝒥 z Ω N ≫ toJac 𝒥 z N := by
    apply Over.OverMorphism.ext
    rw [homEquiv_symm_left]
    exact congrArg Over.Hom.left (map_baseChange_projΩ (toJac 𝒥 z N))
  have h2 : (Over.map sΩ).map (toUnit ((baseChangeOver k Ω).obj (cover 𝒥 z N))) ≫ unitSpec =
      sndΩ 𝒥 z Ω N := by
    apply Over.OverMorphism.ext
    simp [projSpecΩ, unitSpec]
  rw [h1, reassoc_of% h2, ← Category.assoc, translateT, map_translateΩ_fstΩ, translateBy_toJac]

variable (𝒥 k) in
/-- A point of `J` over `Ω`, as a point over `Ω` of the base change `J_k`. -/
private def bcPointHom : (ofTC 𝒥.J).Point Ω →+ (ofTC (𝒥.baseChange k).J).Point Ω where
  toFun t := Additive.ofMul (pointMorph 𝒥 k t)
  map_zero' := by
    rw [pointMorph_zero]
    rfl
  map_add' s t := by
    rw [pointMorph_add]
    rfl

/-- `pointOfSpec` agrees with the point morphism of the base-changed Abel–Jacobi system. -/
private theorem pointOfSpec_eq_pointMorph (t : (ofTC 𝒥.J).Point Ω) :
    pointOfSpec (pointMorph 𝒥 k t) =
      unitSpecΩ Ω ≫ pointMorph (𝒥.baseChange k) Ω (bcPointHom 𝒥 k t) := by
  have hu : (Over.map sΩ).map (unitSpecΩ Ω) ≫ specTower = unitSpec := by
    ext
    simp [unitSpecΩ, specTower, unitSpec]
  rw [pointOfSpec, ← hu, Category.assoc]
  exact (Over.mapPullbackAdj sΩ).homEquiv_naturality_left _ _

variable (z Ω) in
/-- The Jacobian coordinate `(C_N)_Ω → (J_k)_Ω`. -/
private def jacΩ (N : ℕ) :
    (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ (jac (𝒥.baseChange k) Ω).toOver :=
  (baseChangeOver k Ω).map (toJac 𝒥 z N)

private theorem translateT_comp_jacΩ {N : ℕ} (t : Torsion 𝒥 Ω N) :
    translateT 𝒥 z t ≫ jacΩ z Ω N = jacΩ z Ω N *
      (toUnit _ ≫ unitSpecΩ Ω ≫ pointMorph (𝒥.baseChange k) Ω
        (bcPointHom 𝒥 k (t : (ofTC 𝒥.J).Point Ω))) := by
  have h1 := translateT_map_toJac (z := z) t
  have h2 : toUnit ((baseChangeOver k Ω).obj (cover 𝒥 z N)) ≫
      pointOfSpec (pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) =
      toUnit _ ≫ unitSpecΩ Ω ≫ pointMorph (𝒥.baseChange k) Ω
        (bcPointHom 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) := by
    rw [pointOfSpec_eq_pointMorph]
    rfl
  rw [h2] at h1
  exact h1

/-- **The translations fixing a morphism**: over an algebraically closed `Ω` of characteristic
`0`, every subgroup `H ⊆ J[N](Ω)` is the group of the translations of `(C_N)_Ω` fixing some
morphism. The morphism is the Jacobian coordinate followed by the quotient of `(J_k)_Ω` by
the finite étale subgroup scheme with `Ω`-points `H`. -/
theorem exists_translateT_comp_eq_self_iff [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    (H : AddSubgroup (Torsion 𝒥 Ω N)) :
    ∃ (V : Over (Spec (.of Ω))) (F : (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ V),
      ∀ t : Torsion 𝒥 Ω N, translateT 𝒥 z t ≫ F = F ↔ t ∈ H := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let 𝒥' := 𝒥.baseChange k
  let φ := bcPointHom (Ω := Ω) 𝒥 k
  have hφinj : Function.Injective φ := fun s t h ↦
    pointMorph_injective_aux 𝒥 (Additive.ofMul.injective h)
  have hφ : ∀ t : Torsion 𝒥 Ω N, (φ.comp (Torsion 𝒥 Ω N).subtype) t ∈ Torsion 𝒥' Ω N :=
    fun t ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype, Torsion.nsmul t,
        map_zero])
  let ψ : Torsion 𝒥 Ω N →+ Torsion 𝒥' Ω N := (φ.comp (Torsion 𝒥 Ω N).subtype).codRestrict _ hφ
  let S' := H.map ψ
  obtain ⟨T, j, hTf, hTe, hjm, hjN, hj⟩ := exists_mulKernel 𝒥' Ω hN
  let S : Set (SAV.spec Ω Ω ⟶ T) :=
    {w | ∃ s ∈ S', w ≫ j = pointMorph 𝒥' Ω (s : (ofTC 𝒥'.J).Point Ω)}
  have hgal (σ : Ω ≃ₐ[Ω] Ω) : Standard.specGalHom σ = 𝟙 _ := by
    ext1
    simp only [Over.mk_left, Standard.specGalHom, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.toRingEquiv_toRingHom, Over.homMk_left, Over.id_left, Spec.map_eq_id]
    ext x
    exact σ.commutes x
  obtain ⟨G, i, hio, -, -, hGf, hGe, hrange⟩ :=
    Standard.exists_finiteEtale_subscheme (L := Ω) T S (fun σ x hx ↦ by
      rwa [hgal σ, Category.id_comp])
  have hS (w : SAV.spec Ω Ω ⟶ T) : (∃ h : SAV.spec Ω Ω ⟶ G, h ≫ i = w) ↔
      ∃ s ∈ S', w ≫ j = pointMorph 𝒥' Ω (s : (ofTC 𝒥'.J).Point Ω) :=
    Set.ext_iff.mp hrange w
  have hts := translationSubgroup_of_torsion_points j hjN hj i S' hS
  have : Mono (i ≫ j) := hts.mono
  have hcl : IsClosedImmersion (i ≫ j).left := by
    have : IsFinite ((i ≫ j).left ≫ (jac 𝒥' Ω).toOver.hom) := by
      rw [Over.w]
      exact hGf
    have : IsFinite (i ≫ j).left := IsFinite.of_comp _ (jac 𝒥' Ω).toOver.hom
    exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨B, q, -, -, -, -, hker, -⟩ :=
    Standard.exists_abelianVariety_quotient (jac 𝒥' Ω) (i ≫ j) hcl hts.one hts.inv hts.mul
  have hP (t : Torsion 𝒥 Ω N) :
      pointMorph 𝒥' Ω (φ t) ≫ AbelianVariety.Hom.toOverHom q = 1 ↔ t ∈ H := by
    rw [hker]
    constructor
    · rintro ⟨h, hh, -⟩
      obtain ⟨s, hs, hsj⟩ := (hS (h ≫ i)).mp ⟨h, rfl⟩
      obtain ⟨t₀, ht₀, rfl⟩ := AddSubgroup.mem_map.mp hs
      rw [Category.assoc, hh] at hsj
      have h₀ : t = t₀ := Subtype.ext (hφinj (pointMorph_injective_aux 𝒥' hsj))
      rwa [h₀]
    · intro ht
      have hPN : pointMorph 𝒥' Ω (φ t) ^ N = 1 := by
        rw [← pointMorph_nsmul, ← map_nsmul, Torsion.nsmul t, map_zero, pointMorph_zero]
      obtain ⟨w, hw⟩ := hj _ hPN
      obtain ⟨h, hh⟩ := (hS w).mpr ⟨ψ t, AddSubgroup.mem_map_of_mem ψ ht, hw⟩
      have hh' : h ≫ i ≫ j = pointMorph 𝒥' Ω (φ t) := by rw [← Category.assoc, hh, hw]
      exact ⟨h, hh', fun h' hh'' ↦ (cancel_mono (i ≫ j)).mp (hh''.trans hh'.symm)⟩
  refine ⟨B.toOver, jacΩ z Ω N ≫ AbelianVariety.Hom.toOverHom q, fun t ↦ ?_⟩
  rw [← Category.assoc, translateT_comp_jacΩ, MonObj.mul_comp, mul_eq_left, ← hP t,
    Category.assoc, Category.assoc,
    comp_eq_one_iff_of_section _ (pointΩ Ω (basePoint 𝒥 z N)) (toUnit_unique _ _),
    comp_eq_one_iff_of_section _ _ toUnit_unitSpecΩ]

end SectionConjecture.LocalCover
