import SectionConjecture.Standard.GaloisDescentHom
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import SectionConjecture.Foundations.GaloisDescentEnd
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# Density of the graphs of field automorphisms

For the descent of the projector in §4 (splitlocal.tex, l.72–74) the algebraically closed
overfield can be transcendental over the base field. The graphs of its automorphisms form
a dense family in the double fiber product once the Galois tensor map is injective.
`existsUnique_galoisDescent_hom_of_dense` then descends maps from smooth schemes to separated
schemes. `exists_end_of_galoisTensorHom_injective` applies this to abelian varieties.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

private def pairEval (σ : L ≃ₐ[K] L) : L ⊗[K] L →+* L :=
  (Pi.evalRingHom _ σ).comp (galoisTensorHom K L).toRingHom

private theorem spec_pairEval (σ : L ≃ₐ[K] L) :
    Spec.map (CommRingCat.ofHom (pairEval σ)) ≫ (pullbackSpecIso K L L).inv = galoisPair σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSpecIso_inv_fst, galoisPair, pullback.lift_fst,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    change galoisTensorHom K L (x ⊗ₜ (1 : L)) σ = x
    simp [galoisTensorHom_tmul]
  · rw [Category.assoc, pullbackSpecIso_inv_snd, galoisPair, pullback.lift_snd, ← Spec.map_comp]
    congr 1
    ext x
    change galoisTensorHom K L ((1 : L) ⊗ₜ x) σ = σ x
    simp [galoisTensorHom_tmul]

/-- The images of the graphs of automorphisms are jointly dense in the double fiber product. -/
theorem dense_galoisPair (hinj : Function.Injective (galoisTensorHom K L)) :
    Dense (⋃ σ : L ≃ₐ[K] L, Set.range (galoisPair σ)) := by
  let S : Set (PrimeSpectrum (L ⊗[K] L)) :=
    ⋃ σ : L ≃ₐ[K] L, Set.range (PrimeSpectrum.comap (pairEval σ))
  have hS : Dense S := by
    have hz : PrimeSpectrum.vanishingIdeal S = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      apply Ideal.mem_bot.mpr
      apply hinj
      rw [map_zero]
      funext σ
      exact (PrimeSpectrum.mem_vanishingIdeal S x).mp hx
        (PrimeSpectrum.comap (pairEval σ) ⟨⊥, inferInstance⟩)
        (Set.mem_iUnion.mpr ⟨σ, _, rfl⟩)
    rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hz,
      PrimeSpectrum.zeroLocus_bot]
  let e := (pullbackSpecIso K L L).inv
  refine (e.surjective.denseRange.dense_image e.continuous hS).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨σ, y, rfl⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨σ, y, ?_⟩
  rw [← spec_pairEval]
  rfl

/-- Injectivity into the product of fields also gives reducedness of the double fiber product. -/
theorem isReduced_galoisPullback (hinj : Function.Injective (galoisTensorHom K L)) :
    AlgebraicGeometry.IsReduced (pullback sL sL) := by
  have : _root_.IsReduced (L ⊗[K] L) := isReduced_of_injective (galoisTensorHom K L) hinj
  exact isReduced_of_isOpenImmersion (pullbackSpecIso K L L).hom

/-- A morphism over `L` between the base changes of a smooth `K`-scheme and a separated
`K`-scheme descends when it commutes with the `K`-automorphisms of `L`, provided the Galois
points are dense in the reduced double base change of `Spec L`. -/
theorem existsUnique_galoisDescent_hom_of_dense [IsReduced (pullback sL sL)]
    (X Y : Over (Spec (.of K))) [Smooth X.hom] [IsSeparated Y.hom]
    (hd : Dense (⋃ σ : L ≃ₐ[K] L, Set.range (galoisPair σ)))
    (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ) :
    ∃! g : X ⟶ Y, (Over.pullback sL).map g = f := by
  have : Flat sL := inferInstance
  have : Surjective sL := inferInstance
  have : QuasiCompact sL := inferInstance
  let S := pullback sL sL
  let c : S ⟶ Spec (.of K) := pullback.fst sL sL ≫ sL
  let D := pullback X.hom c
  let d : D ⟶ S := pullback.snd X.hom c
  let v : D ⟶ X.left := pullback.fst X.hom c
  have hD₁ : v ≫ X.hom = (d ≫ pullback.fst sL sL) ≫ sL := by
    rw [Category.assoc]
    exact pullback.condition
  have hD₂ : v ≫ X.hom = (d ≫ pullback.snd sL sL) ≫ sL := by
    rw [Category.assoc, ← pullback.condition]
    exact hD₁.trans (Category.assoc _ _ _)
  let r₁ : D ⟶ (baseChangeField L X).left := pullback.lift v _ hD₁
  let r₂ : D ⟶ (baseChangeField L X).left := pullback.lift v _ hD₂
  have hr₁f : r₁ ≫ pullback.fst X.hom sL = v := pullback.lift_fst _ _ _
  have hr₂f : r₂ ≫ pullback.fst X.hom sL = v := pullback.lift_fst _ _ _
  have hr₁s : r₁ ≫ pullback.snd X.hom sL = d ≫ pullback.fst sL sL := pullback.lift_snd _ _ _
  have hr₂s : r₂ ≫ pullback.snd X.hom sL = d ≫ pullback.snd sL sL := pullback.lift_snd _ _ _
  let F : (baseChangeField L X).left ⟶ Y.left := f.left ≫ pullback.fst Y.hom sL
  have hfw : f.left ≫ pullback.snd Y.hom sL = pullback.snd X.hom sL := Over.w f
  have hFw : F ≫ Y.hom = pullback.fst X.hom sL ≫ X.hom := by
    rw [show F = _ from rfl, Category.assoc, pullback.condition,
      ← Category.assoc, hfw, ← pullback.condition]
  have heq : r₁ ≫ F = r₂ ≫ F := by
    have : Smooth d := inferInstanceAs (Smooth (pullback.snd X.hom c))
    have : IsReduced S := inferInstanceAs (IsReduced (pullback sL sL))
    have : IsReduced D := Smooth.isReduced d
    let R (σ : L ≃ₐ[K] L) := pullback d (galoisPair σ)
    let ι : (∐ R) ⟶ D := Sigma.desc fun σ ↦ pullback.fst d (galoisPair σ)
    have hi (σ : L ≃ₐ[K] L) :
        Sigma.ι R σ ≫ ι = pullback.fst d (galoisPair σ) := Sigma.ι_comp_desc _ _
    have hpre := hd.preimage d.isOpenMap
    have : IsDominant ι := by
      refine ⟨hpre.mono ?_⟩
      intro x hx
      obtain ⟨σ, y, hy⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u, hu, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      refine ⟨Sigma.ι R σ u, ?_⟩
      simpa only [← Scheme.Hom.comp_apply, hi] using hu
    refine ext_of_isDominant_of_isSeparated Y.hom ?_ ι ?_
    · rw [Category.assoc, hFw, reassoc_of% hr₁f, Category.assoc, hFw, reassoc_of% hr₂f]
    · apply Sigma.hom_ext
      intro σ
      simp only [← Category.assoc, hi]
      let j : R σ ⟶ D := pullback.fst d (galoisPair σ)
      have hj : j ≫ d = pullback.snd d (galoisPair σ) ≫ galoisPair σ := pullback.condition
      have hpair₁ : galoisPair σ ≫ pullback.fst sL sL = 𝟙 _ := pullback.lift_fst _ _ _
      have hpair₂ : galoisPair σ ≫ pullback.snd sL sL =
          Spec.map (CommRingCat.ofHom (σ : L →+* L)) := pullback.lift_snd _ _ _
      have hj₁ : j ≫ d ≫ pullback.fst sL sL = pullback.snd d (galoisPair σ) := by
        rw [← Category.assoc, hj, Category.assoc, hpair₁, Category.comp_id]
      have hj₂ : j ≫ d ≫ pullback.snd sL sL =
          pullback.snd d (galoisPair σ) ≫ Spec.map (CommRingCat.ofHom (σ : L →+* L)) := by
        rw [← Category.assoc, hj, Category.assoc, hpair₂]
      have hr : j ≫ r₂ = j ≫ r₁ ≫ galoisConj X σ := by
        apply pullback.hom_ext
        · simp only [Category.assoc, galoisConj_fst, hr₂f, hr₁f]
        · simp only [Category.assoc, hr₂s, galoisConj_snd, reassoc_of% hr₁s]
          rw [hj₂, ← reassoc_of% hj₁]
      change (j ≫ r₁) ≫ F = (j ≫ r₂) ≫ F
      rw [hr]
      simp only [F, Category.assoc]
      rw [reassoc_of% (hf σ), galoisConj_fst Y σ]
  have hcomp : ∀ {Z : Scheme} (g₁ g₂ : Z ⟶ (baseChangeField L X).left),
      g₁ ≫ pullback.fst X.hom sL = g₂ ≫ pullback.fst X.hom sL → g₁ ≫ F = g₂ ≫ F := by
    intro Z g₁ g₂ h
    let t : Z ⟶ S := pullback.lift (g₁ ≫ pullback.snd X.hom sL)
      (g₂ ≫ pullback.snd X.hom sL) (by
        simp only [Category.assoc, ← pullback.condition]
        rw [← Category.assoc, h, Category.assoc])
    have htf : t ≫ pullback.fst sL sL = g₁ ≫ pullback.snd X.hom sL := pullback.lift_fst _ _ _
    have hts : t ≫ pullback.snd sL sL = g₂ ≫ pullback.snd X.hom sL := pullback.lift_snd _ _ _
    let u : Z ⟶ D := pullback.lift (g₁ ≫ pullback.fst X.hom sL) t (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← htf, Category.assoc])
    have huv : u ≫ v = g₁ ≫ pullback.fst X.hom sL := pullback.lift_fst _ _ _
    have hud : u ≫ d = t := pullback.lift_snd _ _ _
    have hu₁ : u ≫ r₁ = g₁ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hr₁f, huv]
      · rw [Category.assoc, hr₁s, ← Category.assoc, hud, htf]
    have hu₂ : u ≫ r₂ = g₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, hr₂f, huv, h]
      · rw [Category.assoc, hr₂s, ← Category.assoc, hud, hts]
    simpa only [← Category.assoc, hu₁, hu₂] using congrArg (u ≫ ·) heq
  let g₀ : X.left ⟶ Y.left := EffectiveEpi.desc (pullback.fst X.hom sL) F hcomp
  have hg₀ : pullback.fst X.hom sL ≫ g₀ = F := EffectiveEpi.fac _ _ hcomp
  have hw : g₀ ≫ Y.hom = X.hom := by
    rw [← cancel_epi (pullback.fst X.hom sL), reassoc_of% hg₀, hFw]
  have hbase : ∀ g' : X ⟶ Y, (Over.pullback sL).map g' = f ↔
      pullback.fst X.hom sL ≫ g'.left = F := by
    intro g'
    constructor
    · rintro rfl
      simp only [Over.pullback_map_left, F]
      exact (pullback.lift_fst _ _ _).symm
    · intro hg'
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Over.pullback_map_left]
        exact (pullback.lift_fst _ _ _).trans hg'
      · simp only [Over.pullback_map_left]
        exact (pullback.lift_snd _ _ _).trans hfw.symm
  refine ⟨Over.homMk g₀ hw, (hbase _).2 hg₀, fun g' hg' ↦ ?_⟩
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst X.hom sL)]
  exact ((hbase g').1 hg').trans hg₀.symm

end SectionConjecture.Standard

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open Standard (galoisConj baseChangeField)
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- Galois-invariant endomorphisms descend if the automorphisms separate the tensor square.
This applies to the geometric projector of §4 over an algebraically closed overfield. -/
theorem exists_end_of_galoisTensorHom_injective
    (hinj : Function.Injective (Standard.galoisTensorHom K L))
    (A : AbelianVariety K) (e : AbelianVariety.End (A.baseChange L))
    (he : ∀ σ : L ≃ₐ[K] L, galoisConjEndRing A σ e = e) :
    ∃ a : AbelianVariety.End A, End.baseChange A L a = e := by
  have := Standard.isReduced_galoisPullback hinj
  have hd := Standard.dense_galoisPair hinj
  let f := End.toHom e
  have hf : ∀ σ : L ≃ₐ[K] L,
      galoisConj A.toOver σ ≫ (toBCHom f).left = (toBCHom f).left ≫ galoisConj A.toOver σ := by
    intro σ
    apply (galoisConjHom_eq_self_iff σ (toBCHom f)).mp
    rw [← toBCHom_galoisConjHomAV, show f = End.toHom e from rfl, ← toHom_galoisConjEnd,
      ← galoisConjEndRing_apply, he σ]
  obtain ⟨g, hg, -⟩ :=
    Standard.existsUnique_galoisDescent_hom_of_dense A.toOver A.toOver hd (toBCHom f) hf
  have hη : η[A.toOver] ≫ g = η[A.toOver] := by
    have h : (Over.pullback sL).map (η[A.toOver] ≫ g) = (Over.pullback sL).map η[A.toOver] := by
      rw [Functor.map_comp, hg]
      have h := unitBC_toBCHom (L := L) f
      rw [unitBC_eq, Category.assoc] at h
      exact (cancel_epi _).mp h
    apply Over.OverMorphism.ext
    rw [← cancel_epi (pullback.fst (𝟙_ (Over (Spec (.of K)))).hom sL),
      ← pullback_map_left_fst, ← pullback_map_left_fst, h]
  refine ⟨End.ofHom ((Hom.equivPointed A A).symm ⟨g, hη⟩), ?_⟩
  apply End.toHom_injective
  rw [End.toHom_baseChange, End.toHom_ofHom]
  apply Hom.toOverHom_injective
  change toBCHom (Hom.baseChange _ L) = toBCHom f
  rw [toBCHom_baseChange, Hom.toOverHom_equivPointed_symm_apply, hg]

end SectionConjecture
