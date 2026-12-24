import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SectionConjecture.Foundations.GaloisDescentEnd

/-! # Base change of effective scheme quotients -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.LocalCover

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- A flat, quasi-compact and surjective morphism of schemes over `k` remains the coequalizer of
its kernel pair after extending the base field to `Ω`. -/
theorem existsUnique_kernelPair_baseChange {R X Q : Over (Spec (.of k))}
    (s t : R ⟶ X) (π : X ⟶ Q) (hπ : IsKernelPair π.left s.left t.left)
    [Flat π.left] [QuasiCompact π.left] [Surjective π.left]
    {V : Over (Spec (.of Ω))} (f : (baseChangeOver k Ω).obj X ⟶ V)
    (hf : (baseChangeOver k Ω).map s ≫ f = (baseChangeOver k Ω).map t ≫ f) :
    ∃! g : (baseChangeOver k Ω).obj Q ⟶ V, (baseChangeOver k Ω).map π ≫ g = f := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let B := baseChangeOver k Ω
  have hpOver : IsKernelPair π s t :=
    IsPullback.of_map (Over.forget (Spec (.of k))) (Over.OverMorphism.ext hπ.w) hπ
  have hpBase : IsKernelPair (B.map π).left (B.map s).left (B.map t).left :=
    (hpOver.map B).map (Over.forget (Spec (.of Ω)))
  have hb : IsPullback (B.map π).left (pullback.fst X.hom i) (pullback.fst Q.hom i) π.left := by
    refine IsPullback.of_right ?_ (pullback_map_left_fst π) (IsPullback.of_hasPullback Q.hom i).flip
    rw [pullback_map_left_snd, Over.w π]
    exact (IsPullback.of_hasPullback X.hom i).flip
  have : Flat (B.map π).left := MorphismProperty.of_isPullback hb.flip ‹Flat π.left›
  have : QuasiCompact (B.map π).left := MorphismProperty.of_isPullback hb.flip ‹QuasiCompact π.left›
  have : Surjective (B.map π).left := MorphismProperty.of_isPullback hb.flip ‹Surjective π.left›
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair (B.map π).left hpBase f.left
    (congrArg Over.Hom.left hf)
  have hgV : g ≫ V.hom = (B.obj Q).hom := by
    rw [← cancel_epi (B.map π).left, ← Category.assoc, hg, Over.w f, Over.w (B.map π)]
  refine ⟨Over.homMk g hgV, Over.OverMorphism.ext hg, fun q hq ↦ ?_⟩
  apply Over.OverMorphism.ext
  rw [← cancel_epi (B.map π).left]
  exact (congrArg Over.Hom.left hq).trans hg.symm

end SectionConjecture.LocalCover
