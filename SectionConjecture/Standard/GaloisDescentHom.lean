import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Galois descent of morphisms of schemes

Item A4c of the Theorem 5.1 work list (#557). In §5 (`sec:metrotower`, splitglobal.tex l.50–59)
the deck group of `C_n/X` acts on the Jacobian `J_n` only geometrically, and the factor `F_n` "is
defined over `K` up to isogeny. The set is stable under `G_K` and unit powers, so the sum of the
character idempotents is rational and the resulting endomorphism up to isogeny descends." The
descent step is Galois descent of morphisms, stated here for a finite Galois extension `L/K`.

For a scheme `X` over `K`, write `X_L` for its base change and, for `σ ∈ Gal(L/K)`,
`galoisConj X σ : X_L → X_L` for the automorphism `id_X × Spec σ` of the underlying scheme. A
morphism `f : X_L → Y_L` over `L` commutes with these automorphisms exactly when it is fixed by
the Galois action on morphisms.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- `Spec L → Spec K`. -/
local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The base change `X_L` of a scheme over `K`. -/
noncomputable abbrev baseChangeField (L : Type) [Field L] [Algebra K L]
    (X : Over (Spec (.of K))) : Over (Spec (.of L)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X

theorem spec_map_galois_comp (σ : L ≃ₐ[K] L) :
    Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact σ.commutes a

/-- The automorphism `id_X × Spec σ` of the underlying scheme of `X_L`, for `σ ∈ Gal(L/K)`. -/
noncomputable def galoisConj (X : Over (Spec (.of K))) (σ : L ≃ₐ[K] L) :
    (baseChangeField L X).left ⟶ (baseChangeField L X).left :=
  pullback.map X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (𝟙 _)
    (Spec.map (CommRingCat.ofHom (σ : L →+* L))) (𝟙 _) (by simp)
    (by rw [Category.comp_id, spec_map_galois_comp])

section GaloisTensor

variable (K L) in
/-- For a Galois extension `L/K`, the map `L ⊗_K L → ∏_{σ ∈ Gal(L/K)} L`,
`x ⊗ y ↦ (x σ(y))_σ`. -/
noncomputable def galoisTensorHom : L ⊗[K] L →ₐ[L] ((L ≃ₐ[K] L) → L) :=
  Algebra.TensorProduct.lift (Algebra.ofId L _) (AlgHom.pi fun σ : L ≃ₐ[K] L ↦ (σ : L →ₐ[K] L))
    fun _ _ ↦ Commute.all _ _

theorem galoisTensorHom_tmul (x y : L) (σ : L ≃ₐ[K] L) :
    galoisTensorHom K L (x ⊗ₜ y) σ = x * σ y := by
  simp [galoisTensorHom]

variable (K L) in
/-- For a finite Galois extension `L/K`, `L ⊗_K L ≅ ∏_{σ ∈ Gal(L/K)} L`. Surjectivity is
Dedekind's independence of characters, and both sides have dimension `[L : K]` over `L`. -/
theorem galoisTensorHom_bijective [FiniteDimensional K L] [IsGalois K L] :
    Function.Bijective (galoisTensorHom K L) := by
  classical
  have hsurj : Function.Surjective (galoisTensorHom K L) := by
    by_contra hns
    have hlt : LinearMap.range (galoisTensorHom K L).toLinearMap < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hns (LinearMap.range_eq_top.mp h)
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    apply hφ
    have hc : ∀ σ : L ≃ₐ[K] L, φ (Pi.single σ 1) = 0 := by
      have hli := (linearIndependent_monoidHom L L).comp
        (fun σ : L ≃ₐ[K] L ↦ (σ : L →* L))
        (fun σ τ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
      refine Fintype.linearIndependent_iff.mp hli _ ?_
      funext y
      have h1 : galoisTensorHom K L (1 ⊗ₜ y) = ∑ σ, σ y • Pi.single σ (1 : L) := by
        funext τ
        simp [galoisTensorHom_tmul, Pi.single_apply, Finset.sum_ite_eq]
      have h2 := hle ⟨1 ⊗ₜ y, rfl⟩
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, h1, map_sum] at h2
      simp only [map_smul, smul_eq_mul] at h2
      simpa [Finset.sum_apply, mul_comm] using h2
    refine LinearMap.pi_ext fun σ x ↦ ?_
    have : (Pi.single σ x : (L ≃ₐ[K] L) → L) = x • Pi.single σ 1 := by
      funext τ
      by_cases h : τ = σ <;> simp [h]
    rw [this, map_smul, hc, smul_zero, LinearMap.zero_apply]
  refine ⟨?_, hsurj⟩
  have hrank : Module.finrank L (L ⊗[K] L) = Module.finrank L ((L ≃ₐ[K] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    exact (IsGalois.card_aut_eq_finrank K L).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (galoisTensorHom K L).toLinearMap)).mpr hsurj

end GaloisTensor

section GaloisCover

/-- The point `(id, Spec σ)` of `Spec L ×_K Spec L`. -/
noncomputable def galoisPair (σ : L ≃ₐ[K] L) :
    Spec (.of L) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (σ : L →+* L)))
    (by rw [Category.id_comp, spec_map_galois_comp])

variable (K L) in
/-- The morphism `∐_{σ ∈ Gal(L/K)} Spec L → Spec L ×_K Spec L` given by the points
`galoisPair σ`. It is an isomorphism for finite Galois `L/K` (`galoisTensorHom_bijective`). -/
noncomputable def galoisSigmaHom :
    (∐ fun _ : L ≃ₐ[K] L ↦ Spec (.of L)) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  sigmaSpec (fun _ : L ≃ₐ[K] L ↦ CommRingCat.of L) ≫
    Spec.map (CommRingCat.ofHom (galoisTensorHom K L).toRingHom) ≫ (pullbackSpecIso K L L).inv

theorem ι_galoisSigmaHom (σ : L ≃ₐ[K] L) :
    Sigma.ι (fun _ : L ≃ₐ[K] L ↦ Spec (.of L)) σ ≫ galoisSigmaHom K L = galoisPair σ := by
  rw [galoisSigmaHom, ← Category.assoc, ι_sigmaSpec]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst, galoisPair, pullback.lift_fst,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp [galoisTensorHom_tmul]
  · rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd, galoisPair, pullback.lift_snd,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    simp [galoisTensorHom_tmul]

instance [FiniteDimensional K L] [IsGalois K L] : IsIso (galoisSigmaHom K L) := by
  have : IsIso (CommRingCat.ofHom (galoisTensorHom K L).toRingHom) :=
    (RingEquiv.ofBijective _ (galoisTensorHom_bijective K L)).toCommRingCatIso.isIso_hom
  rw [galoisSigmaHom]
  infer_instance

end GaloisCover

/-- **Standard result.** Galois descent of morphisms: for a finite Galois extension `L/K` and
schemes `X`, `Y` over `K`, a morphism `X_L → Y_L` over `L` that commutes with the action of
`Gal(L/K)` is the base change of a unique morphism `X → Y` over `K`. This is fpqc descent of
morphisms along `Spec L → Spec K`. A. Grothendieck, *Revêtements étales et groupe fondamental*
(SGA 1), Exposé VIII, §5; S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer,
1990, §6.1 and §6.2; the Stacks Project, Chapter "Descent", section on descent of morphisms.

Proof: `X_L → X` is flat, surjective and quasi-compact, hence an effective epimorphism (Mathlib,
`AlgebraicGeometry.Sites.Fpqc`). So `X_L → Y_L → Y` descends once its two pullbacks to
`X_L ×_X X_L` agree. This follows from the decomposition `Spec L ×_K Spec L ≅ ∐_σ Spec L`
(`galoisSigmaHom`, from `L ⊗_K L ≅ ∏_σ L`), on whose pieces the two projections differ by
`galoisConj σ`. -/
theorem existsUnique_galoisDescent_hom [FiniteDimensional K L] [IsGalois K L]
    (X Y : Over (Spec (.of K))) (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ) :
    ∃! g : X ⟶ Y, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map g = f := by
  have : Flat sL := inferInstance
  have : Surjective sL := inferInstance
  have : QuasiCompact sL := inferInstance
  -- the cover of `Spec L ×_K Spec L` by the points `(id, Spec σ)`
  let 𝒢 := (sigmaOpenCover (fun _ : L ≃ₐ[K] L ↦ Spec (.of L))).pushforwardIso
    (galoisSigmaHom K L)
  have h𝒢 : ∀ σ, 𝒢.f σ = galoisPair σ := fun σ ↦ ι_galoisSigmaHom σ
  have hconjY : ∀ σ : L ≃ₐ[K] L, galoisConj Y σ ≫ pullback.fst Y.hom sL = pullback.fst Y.hom sL :=
    fun σ ↦ by simp only [galoisConj, pullback.lift_fst, Category.comp_id]
  have hcomp : ∀ {Z : Scheme} (g₁ g₂ : Z ⟶ (baseChangeField L X).left),
      g₁ ≫ pullback.fst X.hom sL = g₂ ≫ pullback.fst X.hom sL →
      g₁ ≫ f.left ≫ pullback.fst Y.hom sL = g₂ ≫ f.left ≫ pullback.fst Y.hom sL := by
    intro Z g₁ g₂ h
    let t : Z ⟶ pullback sL sL := pullback.lift (g₁ ≫ pullback.snd _ _) (g₂ ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, h,
        Category.assoc])
    have key : ∀ {W : Scheme} (u : W ⟶ Z) (c : W ⟶ Spec (.of L)) (σ : L ≃ₐ[K] L),
        u ≫ t = c ≫ galoisPair σ →
        u ≫ g₁ ≫ f.left ≫ pullback.fst Y.hom sL = u ≫ g₂ ≫ f.left ≫ pullback.fst Y.hom sL := by
      intro W u c σ ht
      have hu : u ≫ g₂ = u ≫ g₁ ≫ galoisConj X σ := by
        apply pullback.hom_ext
        · simp only [Category.assoc, galoisConj, pullback.lift_fst, Category.comp_id]
          exact congrArg (u ≫ ·) h.symm
        · have h₁ := congrArg (· ≫ pullback.fst sL sL) ht
          have h₂ := congrArg (· ≫ pullback.snd sL sL) ht
          simp only [Category.assoc, t, pullback.lift_fst, pullback.lift_snd, galoisPair,
            Category.comp_id] at h₁ h₂
          simp only [Category.assoc, galoisConj, pullback.lift_snd]
          rw [h₂, ← reassoc_of% h₁]
      rw [reassoc_of% hu, reassoc_of% (hf σ), hconjY]
    exact Scheme.Cover.hom_ext (𝒢.pullback₁ t) _ _ fun σ ↦
      key (pullback.fst t (𝒢.f σ)) (pullback.snd t (𝒢.f σ)) σ
        (pullback.condition.trans (congrArg (pullback.snd t (𝒢.f σ) ≫ ·) (h𝒢 σ)))
  let g₀ : X.left ⟶ Y.left :=
    EffectiveEpi.desc (pullback.fst X.hom sL) (f.left ≫ pullback.fst Y.hom sL) hcomp
  have hg₀ : pullback.fst X.hom sL ≫ g₀ = f.left ≫ pullback.fst Y.hom sL :=
    EffectiveEpi.fac _ _ hcomp
  have hfw : f.left ≫ pullback.snd Y.hom sL = pullback.snd X.hom sL := Over.w f
  have hw : g₀ ≫ Y.hom = X.hom := by
    rw [← cancel_epi (pullback.fst X.hom sL), reassoc_of% hg₀, pullback.condition,
      reassoc_of% hfw, ← pullback.condition]
  have hbase : ∀ g' : X ⟶ Y, (Over.pullback sL).map g' = f ↔
      pullback.fst X.hom sL ≫ g'.left = f.left ≫ pullback.fst Y.hom sL := by
    intro g'
    constructor
    · rintro rfl
      simp only [Over.pullback_map_left]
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
