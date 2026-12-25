import SectionConjecture.Standard.GoodReductionDescent.AmpleExtension
import SectionConjecture.Standard.NeronMapping

/-!
# Semilinear automorphisms of a good model

Let `𝒵` be a good model of `A_T` over a discrete valuation ring `R` of `T`. An automorphism `s` of
`T` over `k` acts on `A_T` through the second factor. If `s` preserves `R`, this action extends to
`𝒵` by the Néron mapping property, and it fixes the generic point of the special fibre.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)

namespace SectionConjecture.Standard.GoodReductionDescent

variable {k : Type} [Field k] {T : Type} [Field T] [Algebra k T] {A : SAV.AbVar k}

/-- The action of an automorphism `s` of `T` over `k` on `A_T`. -/
def twist (A : SAV.AbVar k) (s : T ≃ₐ[k] T) :
    (A.baseChange T).sch.left ⟶ (A.baseChange T).sch.left :=
  pullback.lift (pullback.fst A.sch.hom (AV.baseMap k T))
    (pullback.snd A.sch.hom (AV.baseMap k T) ≫ Spec.map (CommRingCat.ofHom (s : T →+* T))) (by
      have h : Spec.map (CommRingCat.ofHom (s : T →+* T)) ≫ AV.baseMap k T = AV.baseMap k T := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        exact RingHom.ext fun x ↦ s.commutes x
      exact pullback.condition.trans (((Category.assoc _ _ _).trans (congrArg _ h)).symm))

@[reassoc]
theorem twist_proj (s : T ≃ₐ[k] T) : twist A s ≫ proj A T = proj A T :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem twist_hom (s : T ≃ₐ[k] T) : twist A s ≫ (A.baseChange T).sch.hom =
    (A.baseChange T).sch.hom ≫ Spec.map (CommRingCat.ofHom (s : T →+* T)) :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem twist_twist_symm (s : T ≃ₐ[k] T) : twist A s ≫ twist A s.symm = 𝟙 _ := by
  apply isPullback_proj.hom_ext
  · rw [Category.assoc, twist_proj, twist_proj, Category.id_comp]
  · rw [Category.assoc, twist_hom, twist_hom_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Category.id_comp]
    have : ((s : T →+* T).comp (s.symm : T →+* T)) = RingHom.id T :=
      RingHom.ext fun x ↦ s.apply_symm_apply x
    rw [this]
    exact (congrArg _ (Spec.map_id (.of T))).trans (Category.comp_id _)

variable {R : ValuationSubring T} [IsDiscreteValuationRing R] (𝒵 : (A.baseChange T).GoodModel R)

/-- The restriction of `s` to `R`. -/
def restr (s : T ≃ₐ[k] T) (hs : ∀ x, s x ∈ R ↔ x ∈ R) : R ≃+* R where
  toFun x := ⟨s x, (hs x).mpr x.2⟩
  invFun x := ⟨s.symm x, (hs _).mp (by rw [s.apply_symm_apply]; exact x.2)⟩
  left_inv x := Subtype.ext (s.symm_apply_apply _)
  right_inv x := Subtype.ext (s.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul s _ _)
  map_add' x y := Subtype.ext (map_add s _ _)

/-- **Extension of the semilinear action** by the Néron mapping property. -/
theorem exists_twist_extension (s : T ≃ₐ[k] T) (hs : ∀ x, s x ∈ R ↔ x ∈ R) :
    ∃ φ : 𝒵.sch.left ⟶ 𝒵.sch.left, genericInclusion 𝒵 ≫ φ = twist A s ≫ genericInclusion 𝒵 ∧
      φ ≫ 𝒵.sch.hom = 𝒵.sch.hom ≫ Spec.map (CommRingCat.ofHom (restr s hs : R →+* R)) := by
  let ρ : Spec (.of R) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (restr s hs : R →+* R))
  have hρ : IsIso ρ := by
    have : IsIso (CommRingCat.ofHom (restr s hs : R →+* R)) :=
      (restr s hs).toCommRingCatIso.isIso_hom
    infer_instance
  let j₀ : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let σ : Spec (.of T) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom (s : T →+* T))
  have hσ : IsIso σ := by
    have : IsIso (CommRingCat.ofHom (s : T →+* T)) :=
      s.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  have hσρ : σ ≫ j₀ = j₀ ≫ ρ := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  let X : Over (Spec (.of R)) := Over.mk (𝒵.sch.hom ≫ ρ)
  have : Smooth X.hom := inferInstanceAs (Smooth (𝒵.sch.hom ≫ ρ))
  -- the generic fibre of `X` is that of `𝒵`, twisted
  let c : ((genericFibre R).obj X).left ⟶ ((genericFibre R).obj 𝒵.sch).left :=
    pullback.lift (pullback.fst X.hom j₀) (pullback.snd X.hom j₀ ≫ inv σ) (by
      rw [← cancel_mono ρ, Category.assoc, Category.assoc, Category.assoc, ← hσρ,
        IsIso.inv_hom_id_assoc]
      exact pullback.condition)
  let f : (genericFibre R).obj X ⟶ (A.baseChange T).sch :=
    Over.homMk (c ≫ 𝒵.generic.hom.left ≫ twist A s) (by
      have h1 : 𝒵.generic.hom.left ≫ (A.baseChange T).sch.hom = pullback.snd 𝒵.sch.hom j₀ :=
        Over.w 𝒵.generic.hom
      have h2 : c ≫ pullback.snd 𝒵.sch.hom j₀ = pullback.snd X.hom j₀ ≫ inv σ :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, twist_hom, reassoc_of% h1, reassoc_of% h2,
        IsIso.inv_hom_id, Category.comp_id]
      rfl)
  obtain ⟨φ, hφ, -⟩ := 𝒵.existsUnique_lift f
  refine ⟨φ.left, ?_, Over.w φ⟩
  let d : ((genericFibre R).obj 𝒵.sch).left ⟶ ((genericFibre R).obj X).left :=
    pullback.lift (pullback.fst 𝒵.sch.hom j₀) (pullback.snd 𝒵.sch.hom j₀ ≫ σ) (by
      rw [Category.assoc, hσρ, ← pullback.condition_assoc]
      rfl)
  have hc : c ≫ pullback.fst 𝒵.sch.hom j₀ = pullback.fst X.hom j₀ := pullback.lift_fst _ _ _
  have hd : d ≫ pullback.fst X.hom j₀ = pullback.fst 𝒵.sch.hom j₀ := pullback.lift_fst _ _ _
  have hgen : 𝒵.generic.hom.left ≫ 𝒵.generic.inv.left = 𝟙 _ :=
    congrArg Over.Hom.left 𝒵.generic.hom_inv_id
  have hgen' : 𝒵.generic.inv.left ≫ 𝒵.generic.hom.left = 𝟙 _ :=
    congrArg Over.Hom.left 𝒵.generic.inv_hom_id
  have hdc : d ≫ c = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hc, hd, Category.id_comp]
    · have h2 : c ≫ pullback.snd 𝒵.sch.hom j₀ = pullback.snd X.hom j₀ ≫ inv σ :=
        pullback.lift_snd _ _ _
      have h3 : d ≫ pullback.snd X.hom j₀ = pullback.snd 𝒵.sch.hom j₀ ≫ σ :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, h2, reassoc_of% h3, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
  have hf : ((genericFibre R).map φ).left ≫ 𝒵.generic.hom.left =
      c ≫ 𝒵.generic.hom.left ≫ twist A s := congrArg Over.Hom.left hφ
  have hφ' : ((genericFibre R).map φ).left ≫ pullback.fst 𝒵.sch.hom j₀ =
      pullback.fst X.hom j₀ ≫ φ.left := pullback.lift_fst _ _ _
  calc genericInclusion 𝒵 ≫ φ.left
      = 𝒵.generic.inv.left ≫ d ≫ pullback.fst X.hom j₀ ≫ φ.left := by
        rw [reassoc_of% hd, Category.assoc]
    _ = 𝒵.generic.inv.left ≫ d ≫ (((genericFibre R).map φ).left ≫ 𝒵.generic.hom.left) ≫
          𝒵.generic.inv.left ≫ pullback.fst 𝒵.sch.hom j₀ := by
        rw [Category.assoc, reassoc_of% hgen, hφ']
    _ = twist A s ≫ genericInclusion 𝒵 := by
        rw [hf]
        simp only [Category.assoc]
        rw [reassoc_of% hdc, reassoc_of% hgen']

/-- The extension of the semilinear action fixes the generic point of the special fibre. -/
theorem apply_specialPoint (s : T ≃ₐ[k] T) (hs : ∀ x, s x ∈ R ↔ x ∈ R)
    {φ : 𝒵.sch.left ⟶ 𝒵.sch.left}
    (h1 : genericInclusion 𝒵 ≫ φ = twist A s ≫ genericInclusion 𝒵)
    (h2 : φ ≫ 𝒵.sch.hom = 𝒵.sch.hom ≫ Spec.map (CommRingCat.ofHom (restr s hs : R →+* R)))
    {η : 𝒵.sch.left} (hη : 𝒵.sch.hom η = closedPoint R)
    (hηg : ∀ x, 𝒵.sch.hom x = closedPoint R → η ⤳ x) : φ η = η := by
  have := isIntegral_model 𝒵
  have := isSeparated_model 𝒵
  have := (A.baseChange T).integral
  have : IsIntegral (A.baseChange T).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange T).sch.hom
  have hs' (x : T) : s.symm x ∈ R ↔ x ∈ R := by rw [← hs, s.apply_symm_apply]
  -- the extensions of `s` and of its inverse preserve the special fibre
  have key (t : T ≃ₐ[k] T) (ht : ∀ x, t x ∈ R ↔ x ∈ R) {ψ : 𝒵.sch.left ⟶ 𝒵.sch.left}
      (h : ψ ≫ 𝒵.sch.hom = 𝒵.sch.hom ≫ Spec.map (CommRingCat.ofHom (restr t ht : R →+* R))) :
      η ⤳ ψ η := by
    refine hηg _ ?_
    have h3 : 𝒵.sch.hom (ψ η) =
        Spec.map (CommRingCat.ofHom (restr t ht : R →+* R)) (𝒵.sch.hom η) :=
      congrArg (fun φ : 𝒵.sch.left ⟶ Spec (.of R) ↦ φ η) h
    rw [h3, hη]
    have : IsLocalHom (restr t ht : R →+* R) := inferInstance
    exact IsLocalRing.comap_closedPoint (restr t ht : R →+* R)
  obtain ⟨ψ, h3, h4⟩ := exists_twist_extension 𝒵 s.symm hs'
  have : IsDominant (genericInclusion 𝒵) :=
    ⟨(genericInclusion 𝒵).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have h5 : ψ ≫ φ = 𝟙 _ := by
    apply ext_of_isDominant (genericInclusion 𝒵)
    have h6 : twist A s.symm ≫ twist A s = 𝟙 _ := twist_twist_symm s.symm
    calc genericInclusion 𝒵 ≫ ψ ≫ φ = (genericInclusion 𝒵 ≫ ψ) ≫ φ := (Category.assoc _ _ _).symm
      _ = twist A s.symm ≫ genericInclusion 𝒵 ≫ φ := by rw [h3, Category.assoc]
      _ = (twist A s.symm ≫ twist A s) ≫ genericInclusion 𝒵 := by rw [h1, Category.assoc]
      _ = genericInclusion 𝒵 ≫ 𝟙 _ := by rw [h6, Category.id_comp, Category.comp_id]
  have h6 : φ (ψ η) = η := congrArg (fun φ : 𝒵.sch.left ⟶ 𝒵.sch.left ↦ φ η) h5
  have h7 : φ η ⤳ η := by
    have := (key s.symm hs' h4).map φ.continuous
    rwa [h6] at this
  exact (h7.antisymm (key s hs h2)).eq

end SectionConjecture.Standard.GoodReductionDescent
