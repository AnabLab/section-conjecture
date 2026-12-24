import SectionConjecture.Standard.FiniteEtaleSubscheme
import SectionConjecture.PartI.TranslationRelation
import SectionConjecture.PartI.LocalCoverCurve
import SectionConjecture.PartI.LocalCoverQuotient

/-! # The finite étale kernel of multiplication on the Jacobian -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  (k : Type) [Field k] [Algebra K k]

/-- The kernel of multiplication by a positive integer in characteristic zero is finite
étale. This realizes the ambient torsion group for the quotients of §4. -/
theorem exists_mulKernel [CharZero k] {N : ℕ} (hN : 0 < N) :
    ∃ (T : Over (Spec (.of k))) (j : T ⟶ (jac 𝒥 k).toOver),
      IsFinite T.hom ∧ Etale T.hom ∧ Mono j ∧ j ^ N = 1 ∧
      ∀ {V : Over (Spec (.of k))} (u : V ⟶ (jac 𝒥 k).toOver), u ^ N = 1 →
        ∃ v : V ⟶ T, v ≫ j = u := by
  let U := 𝟙_ (Over (Spec (.of k)))
  let e : U ⟶ (jac 𝒥 k).toOver := 1
  let m := mulMap 𝒥 k N
  let T := pullback e m
  let j : T ⟶ (jac 𝒥 k).toOver := pullback.snd e m
  let a : T ⟶ U := pullback.fst e m
  have hp : IsPullback j.left a.left m.left e.left :=
    ((IsPullback.of_hasPullback e m).map (Over.forget _)).flip
  have hm : Etale m.left := by
    unfold m
    rw [mulMap_eq_times]
    exact SAV.AbVar.times_etale _ hN
  have : IsProper m.left := by
    unfold m
    rw [mulMap_eq_times]
    exact SAV.AbVar.times_proper _ N
  have : LocallyQuasiFinite m.left := by
    refine ⟨fun {U} hU {V} hV r ↦ ?_⟩
    let := (m.left.appLE U V r).hom.toAlgebra
    have := (Etale.etale_appLE (f := m.left) hU hV r).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ((jac 𝒥 k).toOver.left, U) Γ((jac 𝒥 k).toOver.left, V))
  have hf : IsFinite m.left := IsFinite.of_isProper_of_locallyQuasiFinite _
  have : IsFinite a.left := MorphismProperty.of_isPullback hp hf
  have : Etale a.left := MorphismProperty.of_isPullback hp hm
  have : Mono e := ⟨fun f g _ ↦ Subsingleton.elim _ _⟩
  refine ⟨T, j, ?_, ?_, inferInstanceAs (Mono (pullback.snd e m)), ?_, ?_⟩
  · rw [← Over.w a]
    change IsFinite (a.left ≫ 𝟙 _)
    infer_instance
  · rw [← Over.w a]
    change Etale (a.left ≫ 𝟙 _)
    infer_instance
  · rw [← comp_mulMap]
    change pullback.snd e m ≫ m = 1
    rw [← pullback.condition]
    exact MonObj.comp_one _
  · intro V u hu
    refine ⟨pullback.lift (CartesianMonoidalCategory.toUnit V) u ?_, pullback.lift_snd _ _ _⟩
    rw [show m = mulMap 𝒥 k N from rfl, comp_mulMap, hu]
    exact MonObj.comp_one _

variable {k 𝒥} {H : Over (Spec (.of k))} {N : ℕ}

section TorsionPoints

variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]

private theorem pointMorph_neg_for_subgroup (t : (ofTC 𝒥.J).Point Ω) :
    pointMorph 𝒥 k (-t) = (pointMorph 𝒥 k t)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← pointMorph_add, neg_add_cancel, pointMorph_zero]

/-- An open subscheme of the torsion of a Jacobian whose geometric points form a subgroup
represents a subgroup on all test schemes. -/
theorem translationSubgroup_of_torsion_points [IsAlgClosed Ω]
    {T : Over (Spec (.of k))} (j : T ⟶ (jac 𝒥 k).toOver) [Mono j]
    (hjN : j ^ N = 1)
    (hj : ∀ {V : Over (Spec (.of k))} (u : V ⟶ (jac 𝒥 k).toOver),
      u ^ N = 1 → ∃ w : V ⟶ T, w ≫ j = u)
    (i : H ⟶ T) [IsOpenImmersion i.left] [IsFinite H.hom]
    (S : AddSubgroup (Torsion 𝒥 Ω N))
    (hS : ∀ w : SAV.spec k Ω ⟶ T, (∃ h : SAV.spec k Ω ⟶ H, h ≫ i = w) ↔
      ∃ t ∈ S, w ≫ j = pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) :
    TranslationSubgroup 𝒥 N (i ≫ j) := by
  let J := (jac 𝒥 k).toOver
  let a := i ≫ j
  have ha : a ^ N = 1 := by rw [← MonObj.comp_pow, hjN, MonObj.comp_one]
  have hMono : Mono i := Over.mono_of_mono_left i
  have hp (x : SAV.spec k Ω ⟶ H) :
      ∃ t ∈ S, x ≫ a = pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω) := by
    simpa only [a, Category.assoc] using (hS (x ≫ i)).mp ⟨x, rfl⟩
  have lift (V : Over (Spec (.of k))) [IsFinite V.hom] (u : V ⟶ J) (hu : u ^ N = 1)
      (h : ∀ x : SAV.spec k Ω ⟶ V,
        ∃ t ∈ S, x ≫ u = pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) :
      ∃ g : V ⟶ H, g ≫ a = u := by
    obtain ⟨w, hw⟩ := hj u hu
    obtain ⟨g, hg, _⟩ := Standard.existsUnique_factor_of_geometricPoints (L := Ω) w i (fun x ↦
      (hS (x ≫ w)).mpr (by simpa only [Category.assoc, hw] using h x))
    exact ⟨g, by
      change g ≫ i ≫ j = u
      rw [← Category.assoc, hg, hw]⟩
  let U := Over.mk (𝟙 (Spec (.of k)))
  have : IsFinite U.hom := inferInstanceAs (IsFinite (𝟙 (Spec (.of k))))
  obtain ⟨e, he⟩ := lift U 1 (one_pow _) (fun x ↦ ⟨0, S.zero_mem, by
    rw [MonObj.comp_one]
    exact (pointMorph_zero (𝒥 := 𝒥) (Ω := Ω) k).symm⟩)
  obtain ⟨v, hv⟩ := lift H a⁻¹ (by rw [inv_pow, ha, inv_one]) (fun x ↦ by
    obtain ⟨t, ht, h⟩ := hp x
    refine ⟨-t, S.neg_mem ht, ?_⟩
    rw [GrpObj.comp_inv, h]
    exact (pointMorph_neg_for_subgroup (t : (ofTC 𝒥.J).Point Ω)).symm)
  have : IsFinite (prod.fst : H ⨯ H ⟶ H).left := MorphismProperty.of_isPullback
    (OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.prod_pb H H).flip ‹IsFinite H.hom›
  have : IsFinite (H ⨯ H).hom := by
    rw [← Over.w (prod.fst : H ⨯ H ⟶ H)]
    infer_instance
  let b₁ : H ⨯ H ⟶ J := prod.fst ≫ a
  let b₂ : H ⨯ H ⟶ J := prod.snd ≫ a
  have hb₁ : b₁ ^ N = 1 := by
    change (prod.fst ≫ a) ^ N = 1
    rw [← MonObj.comp_pow, ha, MonObj.comp_one]
  have hb₂ : b₂ ^ N = 1 := by
    change (prod.snd ≫ a) ^ N = 1
    rw [← MonObj.comp_pow, ha, MonObj.comp_one]
  obtain ⟨m, hm⟩ := lift (H ⨯ H) (b₁ * b₂) (by rw [mul_pow, hb₁, hb₂, mul_one]) (fun x ↦ by
    obtain ⟨s, hs, h₁⟩ := hp (x ≫ prod.fst)
    obtain ⟨t, ht, h₂⟩ := hp (x ≫ prod.snd)
    refine ⟨s + t, S.add_mem hs ht, ?_⟩
    simp only [MonObj.comp_mul, b₁, b₂, ← Category.assoc, h₁, h₂]
    exact (pointMorph_add 𝒥 k (s : (ofTC 𝒥.J).Point Ω) t).symm)
  refine ⟨inferInstanceAs (Mono a), ha, ?_, ?_, ?_⟩
  · intro V
    let l : V ⟶ U := Over.homMk V.hom (Category.comp_id _)
    exact ⟨l ≫ e, by rw [Category.assoc, he, MonObj.comp_one]⟩
  · intro V x
    exact ⟨x ≫ v, by rw [Category.assoc, hv, GrpObj.comp_inv]⟩
  · intro V x y
    refine ⟨prod.lift x y ≫ m, ?_⟩
    rw [Category.assoc, hm, MonObj.comp_mul]
    simp only [a, b₁, b₂, prod.lift_fst_assoc, prod.lift_snd_assoc]

end TorsionPoints

end SectionConjecture.LocalCover
