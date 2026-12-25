import SectionConjecture.Standard.Projective
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Projective morphisms have projective presentations

openai/math has two notions of a projective scheme over an affine base: `IsProjective`, a closed
immersion into `S × ℙ(ι)` for a finite type `ι`, and `ProjectivePresentation`, a closed immersion
into `ℙⁿ_S`. `isProjective_of_projectivePresentation` goes from the second to the first; here is the
converse, for nonempty schemes.
-/

open CategoryTheory Limits AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

namespace SectionConjecture.Standard

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Renaming the variables of a polynomial ring along an equivalence, as a graded homomorphism. -/
noncomputable def gradedRename {ι ι' : Type} (e : ι ≃ ι') :
    MvPolynomial.homogeneousSubmodule ι ℤ →+*ᵍ MvPolynomial.homogeneousSubmodule ι' ℤ where
  __ := (MvPolynomial.rename e : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι' ℤ).toRingHom
  map_mem {_ _} h := MvPolynomial.IsHomogeneous.rename_isHomogeneous h

/-- Renaming along `e.symm` and then along `e` is the identity. -/
theorem gradedRename_comp_symm {ι ι' : Type} (e : ι ≃ ι') :
    (gradedRename e).comp (gradedRename e.symm) = .id _ := by
  ext x : 1
  change MvPolynomial.rename e (MvPolynomial.rename e.symm x) = x
  rw [MvPolynomial.rename_rename]
  simp

/-- Renaming the variables along an equivalence satisfies the hypothesis of `Proj.map`. -/
theorem irrelevant_le_map_gradedRename {ι ι' : Type} (e : ι ≃ ι') :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι' ℤ) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι ℤ)).map
        (gradedRename e) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun i hi x hx => ?_
  have h : gradedRename e (gradedRename e.symm x) = x :=
    DFunLike.congr_fun (gradedRename_comp_symm e) x
  rw [← h]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi
    ((gradedRename e.symm).map_mem hx))

/-- Projective spaces with equivalent index types are isomorphic. -/
theorem nonempty_iso_PSpace {ι ι' : Type} (e : ι ≃ ι') : Nonempty (PSpace ι ≅ PSpace ι') := by
  have h (ι ι' : Type) (e : ι ≃ ι') :
      Proj.map _ (irrelevant_le_map_gradedRename e) ≫
        Proj.map _ (irrelevant_le_map_gradedRename e.symm) = 𝟙 _ := by
    rw [← Proj.map_comp]
    have h1 (g : MvPolynomial.homogeneousSubmodule ι' ℤ →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι' ℤ) (hg : g = .id _) (h) :
        Proj.map g h = 𝟙 _ := by
      subst hg
      exact Proj.map_id
    exact h1 _ (gradedRename_comp_symm e) _
  exact ⟨⟨Proj.map _ (irrelevant_le_map_gradedRename e.symm),
    Proj.map _ (irrelevant_le_map_gradedRename e), h _ _ e.symm, h _ _ e⟩⟩

/-- The projective space without coordinates is empty. -/
theorem isEmpty_PSpace (ι : Type) [IsEmpty ι] : IsEmpty (PSpace ι) := by
  refine ⟨fun (p : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι ℤ)) => ?_⟩
  refine p.not_irrelevant_le fun x hx => ?_
  have h0 : x ∈ MvPolynomial.homogeneousSubmodule ι ℤ 0 := by
    rw [MvPolynomial.eq_C_of_isEmpty x]
    exact MvPolynomial.isHomogeneous_C _ _
  have h1 : GradedRing.proj (MvPolynomial.homogeneousSubmodule ι ℤ) 0 x = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ x).mp hx
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ h0] at h1
  rw [h1]
  exact zero_mem _

/-- A nonempty projective scheme over an affine base has a projective presentation. -/
theorem nonempty_projectivePresentation {X : Scheme.{0}} [Nonempty X] {R : CommRingCat.{0}}
    (f : X ⟶ Spec R) [IsProjective f] :
    Nonempty (ProjectivePresentations.ProjectivePresentation (Over.mk f)) := by
  obtain ⟨ι, _, g₀, hg₀⟩ := IsProjective.embedding (f := f)
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := isEmpty_PSpace ι
    exact isEmptyElim (g₀ (Nonempty.some ‹Nonempty X›))
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (ι ≃ Fin (n + 1)) := by
    refine ⟨Nat.card ι - 1, ⟨(Finite.equivFin ι).trans (finCongr ?_)⟩⟩
    have := Nat.card_pos (α := ι)
    omega
  obtain ⟨i⟩ := nonempty_iso_PSpace e
  let g : X ⟶ PSpace (Fin (n + 1)) := g₀ ≫ i.hom
  have hg : IsClosedImmersion (prod.lift f g) := by
    have : prod.lift f g = prod.lift f g₀ ≫ prod.map (𝟙 _) i.hom := by simp [g]
    rw [this]
    infer_instance
  let P := ProjectivePresentations.affineProjectiveSpace ℤ n
  let g' : X ⟶ P.left := g
  let q := Spec.map (CommRingCat.ofHom (algebraMap ℤ R))
  let k : Over.mk f ⟶ (Over.pullback q).obj P :=
    Over.homMk (pullback.lift g' f (specZIsTerminal.hom_ext _ _)) (pullback.lift_snd ..)
  have hk : IsClosedImmersion k.left := by
    let m : pullback P.hom q ⟶ Spec R ⨯ PSpace (Fin (n + 1)) :=
      prod.lift (pullback.snd _ _) (pullback.fst P.hom q)
    have hm1 : m ≫ prod.fst = pullback.snd P.hom q := prod.lift_fst ..
    have hm2 : m ≫ prod.snd = pullback.fst P.hom q := prod.lift_snd ..
    have hm : Mono m := by
      refine ⟨fun a b hab => ?_⟩
      apply pullback.hom_ext
      · exact (congrArg (a ≫ ·) hm2.symm).trans ((Category.assoc ..).symm.trans
          ((congrArg (· ≫ prod.snd) hab).trans ((Category.assoc ..).trans (congrArg (b ≫ ·) hm2))))
      · exact (congrArg (a ≫ ·) hm1.symm).trans ((Category.assoc ..).symm.trans
          ((congrArg (· ≫ prod.fst) hab).trans ((Category.assoc ..).trans (congrArg (b ≫ ·) hm1))))
    have h : k.left ≫ m = prod.lift f g := by
      apply prod.hom_ext
      · rw [Category.assoc, hm1, prod.lift_fst]
        exact pullback.lift_snd ..
      · rw [Category.assoc, hm2, prod.lift_snd]
        exact pullback.lift_fst ..
    have : IsClosedImmersion (k.left ≫ m) := h ▸ hg
    exact IsClosedImmersion.of_comp k.left m
  let e' := (SpaceBaseChange.affineProjectiveSpaceBaseChangeIso (R := ℤ) (A := R) n).symm ≪≫
    (SpaceBaseChange.projectiveSpaceOverSpecIso R n).symm
  refine ⟨⟨n, k ≫ e'.hom, ?_⟩⟩
  have : IsIso e'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e'.hom))
  rw [Over.comp_left]
  infer_instance

end SectionConjecture.Standard
