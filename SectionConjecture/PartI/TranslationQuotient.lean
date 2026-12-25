import SectionConjecture.Foundations.FiniteFlatCurve
import SectionConjecture.PartI.PointProduct
import SectionConjecture.PartI.TranslationRelation
import SectionConjecture.Foundations.KernelPairBaseChange
import SectionConjecture.Foundations.EtaleQuotient
import SectionConjecture.PartI.LocalCoverKernel

/-!
# Quotient by a finite étale translation subgroup

The action relation on `C_N` (§4, splitlocal.tex l.21–75) is effective, and its coequalizer
remains a quotient after base change. Testing the relation on geometric points of the
subgroup identifies the invariant maps with the ones fixed by all the given translations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.LocalCover.TranslationSubgroup

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] (z : X.Point k)
  {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
  {H : Over (Spec (.of k))} {N : ℕ} {i : H ⟶ (jac 𝒥 k).toOver} (hi : TranslationSubgroup 𝒥 N i)

local notation "B" => baseChangeOver k Ω

/-- On the geometric component indexed by a point of the translation subgroup, the target
of the relation is the corresponding translation. -/
theorem pointProductIncl_target (x : SAV.spec k Ω ⟶ H) (t : Torsion 𝒥 Ω N)
    (hx : x ≫ i = pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) :
    pointProductIncl x ≫ (B).map (hi.target z) = translateT 𝒥 z t := by
  apply hom_ext_projΩ
  rw [Functor.map_comp, Category.assoc, map_baseChange_projΩ, ← Category.assoc,
    pointProductIncl_projΩ, lift_target]
  simp only [Category.assoc, hx]
  exact (map_translateΩ_fstΩ 𝒥 _ _).symm

variable [IsFinite H.hom] [Etale H.hom] [IsAlgClosed Ω]

/-- Testing an equalizer on the geometric translations suffices over `Ω`. -/
theorem invariant_iff (S : AddSubgroup (Torsion 𝒥 Ω N))
    (hS : Set.range (fun x : SAV.spec k Ω ⟶ H ↦ x ≫ i) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) S)
    {V : Over (Spec (.of Ω))} (f : (B).obj (cover 𝒥 z N) ⟶ V) :
    (B).map prod.snd ≫ f = (B).map (hi.target z) ≫ f ↔
      ∀ t ∈ S, translateT 𝒥 z t ≫ f = f := by
  constructor
  · intro h t ht
    obtain ⟨x, hx⟩ := Set.mem_range.mp (hS.symm ▸ Set.mem_image_of_mem
      (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) ht)
    rw [← hi.pointProductIncl_target z x t hx, Category.assoc, ← h, pointProductIncl_snd_assoc]
  · intro h
    apply hom_ext_pointProductIncl
    intro x
    have hx : x ≫ i ∈ Set.range (fun x : SAV.spec k Ω ⟶ H ↦ x ≫ i) := ⟨x, rfl⟩
    rw [hS] at hx
    obtain ⟨t, ht, hx⟩ := hx
    rw [pointProductIncl_snd_assoc, ← Category.assoc, hi.pointProductIncl_target z x t hx.symm,
      h t ht]

/-- Every subgroup action arising in §4 has a finite étale quotient, effective on the
underlying schemes. -/
theorem exists_quotient [CharZero k] (hN : 0 < N) :
    ∃ (Q : Over (Spec (.of k))) (π : cover 𝒥 z N ⟶ Q),
      IsFinite π.left ∧ Etale π.left ∧ Surjective π.left ∧
      IsKernelPair π.left (prod.snd : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N).left (hi.target z).left ∧
      ∀ {V : Over (Spec (.of k))} (f : cover 𝒥 z N ⟶ V), prod.snd ≫ f = hi.target z ≫ f →
        ∃! g : Q ⟶ V, π ≫ g = f := by
  let C := cover 𝒥 z N
  let s : H ⨯ C ⟶ C := prod.snd
  let t := hi.target z
  have := isFinite_toCurve 𝒥 z hN
  obtain ⟨Q, p, q, hp, hf, he, hs, hk, hu⟩ :=
    exists_etale_quotient_of_isAffineHom H.hom C.hom _ s.left t.left (prod_pb H C)
      (hi.relation_left z).some (s.w.trans t.w.symm) (toCurve 𝒥 z N).left
      (congrArg Over.Hom.left (hi.target_toCurve z).symm)
  let Y := Over.mk (q ≫ (X.baseChange k).hom)
  let π : C ⟶ Y := Over.homMk p (by
    change p ≫ q ≫ (X.baseChange k).hom = _
    rw [← Category.assoc, hp, Over.w])
  refine ⟨Y, π, hf, he, hs, hk, ?_⟩
  intro V f h
  obtain ⟨g, hg, hg'⟩ := hu V.left f.left (congrArg Over.Hom.left h)
  have hw : g ≫ V.hom = Y.hom := by
    rw [← cancel_epi p, ← Category.assoc, hg, Over.w]
    exact π.w.symm
  refine ⟨Over.homMk g hw, Over.OverMorphism.ext hg, fun a ha ↦ ?_⟩
  exact Over.OverMorphism.ext (hg' a.left (congrArg Over.Hom.left ha))

include hi in
/-- Keep the finite étale surjection and kernel pair in the quotient construction.
The two projections of the kernel pair are the projection and the translation action
(draft §4, `splitlocal.tex` l.21–33 and l.52–60). -/
theorem exists_effective_coverQuotient [CharZero k] (hN : 0 < N)
    (S : AddSubgroup (Torsion 𝒥 Ω N))
    (hS : Set.range (fun x : SAV.spec k Ω ⟶ H ↦ x ≫ i) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) S) :
    ∃ q : CoverQuotient 𝒥 z Ω N S, IsFinite q.π.left ∧ Etale q.π.left ∧ Surjective q.π.left ∧
      IsKernelPair q.π.left (prod.snd : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N).left (hi.target z).left := by
  obtain ⟨Q, π, hf, he, hs, hk, hu⟩ := hi.exists_quotient z hN
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothProjCurve 𝒥 z hN
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsFinite (e.hom ≫ π).left := inferInstanceAs (IsFinite (e.hom.left ≫ π.left))
  have : Etale (e.hom ≫ π).left := inferInstanceAs (Etale (e.hom.left ≫ π.left))
  have : Surjective (e.hom ≫ π).left := inferInstanceAs (Surjective (e.hom.left ≫ π.left))
  let D := C.ofFiniteEtale Q (e.hom ≫ π)
  let s := (prod.snd : H ⨯ cover 𝒥 z N ⟶ cover 𝒥 z N)
  have heq : s ≫ π = hi.target z ≫ π := Over.OverMorphism.ext hk.w
  refine ⟨⟨D, π, (hi.invariant_iff z S hS ((B).map π)).mp ?_, ?_, ?_⟩, hf, he, hs, hk⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, show prod.snd ≫ π = _ from heq]
  · intro V f h
    apply hu f
    have h' := (hi.invariant_iff z S hS ((B).map f)).mpr h
    rw [← Functor.map_comp, ← Functor.map_comp] at h'
    apply Over.OverMorphism.ext
    rw [← cancel_epi (pullback.fst (H ⨯ cover 𝒥 z N).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))),
      ← pullback_map_left_fst, ← pullback_map_left_fst, h']
  · intro V f h
    exact existsUnique_kernelPair_baseChange s (hi.target z) π hk f
      ((hi.invariant_iff z S hS f).mpr h)

include hi in
/-- The quotient of the finite étale subgroup scheme has both universal properties of
the local cover quotient (§4, splitlocal.tex l.21–75). -/
theorem exists_coverQuotient_of_translationSubgroup [CharZero k] (hN : 0 < N)
    (S : AddSubgroup (Torsion 𝒥 Ω N))
    (hS : Set.range (fun x : SAV.spec k Ω ⟶ H ↦ x ≫ i) =
      Set.image (fun t : Torsion 𝒥 Ω N ↦ pointMorph 𝒥 k (t : (ofTC 𝒥.J).Point Ω)) S) :
    Nonempty (CoverQuotient 𝒥 z Ω N S) := by
  obtain ⟨q, -⟩ := hi.exists_effective_coverQuotient z hN S hS
  exact ⟨q⟩

end SectionConjecture.LocalCover.TranslationSubgroup
