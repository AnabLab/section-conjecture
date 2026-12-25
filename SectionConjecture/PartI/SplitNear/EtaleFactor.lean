import SectionConjecture.AbelianVarieties.FlatTorsion
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.Standard.IdentityComponent
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.FiniteImages
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Etale
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Finite.GroupHomFlat
import OAI.AlgebraicGeometry.Picard.Homomorphisms.FinitePresentation
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Epi
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.PreimageQuotient
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme

/-!
# Multiplication by `p^n` through the étale quotient of `𝒜[p^n]`

Draft §4, `splitlocal.tex` l.14–24: over the henselian ring `O_k`, the connected–étale sequence
`0 → G⁰ → G → G^ét → 0` of `G = 𝒜[N]` factors multiplication by `N` on the abelian scheme `𝒜` as
`[N] = ψ ∘ φ`. Here `φ : 𝒜 → 𝒜/G⁰` is finite, flat and surjective with connected kernel `G⁰`, and
`ψ : 𝒜/G⁰ → 𝒜` is finite étale with kernel `G^ét`. This is the input of
`SplitLocal.exists_finiteEtaleCover` in `SplitNear/EtaleTower.lean`, which imports this file.

* `CpExt.henselianLocalRing_placeSubring`: `O_k` is henselian;
* `AV.etale_kernel_of_comp_eq`: if `φ` is finite, flat and surjective and the kernel of `φ ≫ ψ`
  maps onto an étale group scheme with the kernel of `φ` as kernel, the kernel of `ψ` is étale;
* `AV.exists_etaleFactor`: the factorization for a homomorphism `m` of an abelian scheme and a
  quotient of its kernel onto a finite étale group scheme with connected kernel, from
  openai/math's quotient of an abelian scheme by a finite locally free subgroup scheme;
* `AV.exists_etaleFactor_pow`: the factorization of `[N]` over a henselian local ring, from the
  connected–étale sequence `Standard.exists_connected_etale_sequence`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture

/-- A ring isomorphic to a henselian local ring is a henselian local ring. Private: #1960 adds
the same fact publicly in `AbelianVarieties/FormalCoordinates.lean`. -/
private theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing S] (e : R ≃+* S) : HenselianLocalRing R := by
  have : IsLocalRing R := e.symm.isLocalRing
  let g : R →+* S := e
  have hmem (x : R) : g x ∈ IsLocalRing.maximalIdeal S ↔ x ∈ IsLocalRing.maximalIdeal R := by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff e x)
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian (f.map g) (hf.map _) (g a₀)
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact (hmem _).mpr h₁)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
        exact h₂.map _)
  have hgb : g (e.symm b) = b := e.apply_symm_apply b
  refine ⟨e.symm b, e.injective ?_, (hmem _).mp ?_⟩
  · have h := Polynomial.eval₂_at_apply (p := f) g (e.symm b)
    rw [← Polynomial.eval_map, hgb] at h
    change g (f.eval (e.symm b)) = g 0
    rw [map_zero, ← h]
    exact hb
  · rw [map_sub, hgb]
    exact hba

namespace CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **`O_k` is henselian** (splitlocal.tex l.14–15, for the connected–étale sequence over `O_k`):
`O_k` is isomorphic to the ring of integers of the intermediate field `⊥ ≅ k` of `ℂ_p / k`, which
is henselian (`henselianLocalRing_intSubring`). -/
theorem henselianLocalRing_placeSubring :
    HenselianLocalRing (placeSubring p (algebraMap k ℂ_[p])) := by
  have := henselianLocalRing_intSubring p (⊥ : IntermediateField k ℂ_[p]) inferInstance
  let f : placeSubring p (algebraMap k ℂ_[p]) →+* intSubring p (⊥ : IntermediateField k ℂ_[p]) :=
    (algebraMap k (⊥ : IntermediateField k ℂ_[p])).restrict _ _ fun _ hx => hx
  refine henselianLocalRing_of_ringEquiv (RingEquiv.ofBijective f ⟨fun x y hxy => ?_, ?_⟩)
  · exact Subtype.ext ((algebraMap k _).injective (congrArg Subtype.val hxy))
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp y.2
    have hxy : algebraMap k (⊥ : IntermediateField k ℂ_[p]) x = y := Subtype.ext hx
    refine ⟨⟨x, ?_⟩, Subtype.ext hxy⟩
    change algebraMap k (⊥ : IntermediateField k ℂ_[p]) x ∈ intSubring p ⊥
    rw [hxy]
    exact hy

end CpExt

namespace AV

open OAI.AlgebraicGeometry.Picard.PoincareBundle
open OAI.AlgebraicGeometry.Picard.PoincareBundle.Kernel.Scheme
open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.FiniteImages.Construction.Schemes
  (finite_of_proper_of_surjective_comp)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Etale.Construction
  (quotient_etale_of_etale_kernel)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Finite.GroupHomFlat.Construction
  (finite_surjective_groupHom_flat)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication.Construction
  (multiplication_finite_flat multiplication_surjective)
open OAI.AlgebraicGeometry.Picard.Homomorphisms.FinitePresentation.Construction
  (locallyOfFinitePresentation_of_comp_of_finiteType)
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.AbelianQuotient.Construction
  (FiniteLocallyFree)
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.Scheme.Construction
  (exists_abelian_scheme_quotient)

attribute [local instance] kernelGroup

universe u

/-- **The kernel of `ψ` is étale.** Let `φ : A → B` be a finite flat surjective homomorphism,
`ψ : B → C` a homomorphism with `φ ≫ ψ = m`, and `π : ker m → E` an effective epimorphism onto
an étale group scheme whose kernel is the kernel of `φ`. The restriction of `φ` maps `ker m` onto
`ker ψ`, again with kernel `ker φ` (`PreimageQuotient.effectiveEpi`), so `ker ψ ≅ E` is étale. -/
theorem etale_kernel_of_comp_eq {S : Scheme.{u}} {A B C E : Over S} [GrpObj A] [GrpObj B]
    [GrpObj C] [GrpObj E] (φ : A ⟶ B) (ψ : B ⟶ C) (m : A ⟶ C) (h : φ ≫ ψ = m) [IsMonHom φ]
    [IsMonHom ψ] [IsMonHom m] [IsFinite φ.left] [Flat φ.left] [Surjective φ.left]
    (π : kernelObject m ⟶ E) [IsMonHom π] [EffectiveEpi π] [Etale E.hom]
    (hπ : ∀ (T : Over S) (x : T ⟶ kernelObject m),
      x ≫ π = 1 ↔ (x ≫ kernelInclusion m) ≫ φ = 1) :
    Etale (kernelObject ψ).hom := by
  subst h
  have : EffectiveEpi (Kernel.PreimageQuotient.map φ ψ) :=
    Kernel.PreimageQuotient.effectiveEpi φ ψ
  obtain ⟨d, hd, -⟩ := Epi.Construction.exists_unique_morphism_of_kernel_trivial π
    (Kernel.PreimageQuotient.map φ ψ) fun T x hx => by
      apply (cancel_mono (kernelInclusion ψ)).mp
      rw [Category.assoc, Kernel.PreimageQuotient.map_inclusion, ← Category.assoc,
        (hπ T x).mp hx, MonObj.one_comp]
  obtain ⟨d', hd', -⟩ := Epi.Construction.exists_unique_morphism_of_kernel_trivial
    (Kernel.PreimageQuotient.map φ ψ) π fun T x hx => by
      rw [hπ, Category.assoc, ← Kernel.PreimageQuotient.map_inclusion, ← Category.assoc, hx,
        MonObj.one_comp]
  have e : E ≅ kernelObject ψ :=
    { hom := d
      inv := d'
      hom_inv_id := by rw [← cancel_epi π, reassoc_of% hd, hd', Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (Kernel.PreimageQuotient.map φ ψ), reassoc_of% hd', hd,
          Category.comp_id] }
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
  rw [← Over.w e.inv]
  infer_instance

/-- **A homomorphism with étale kernel is étale**, if it is flat and locally of finite
presentation (openai/math's `quotient_etale_of_etale_kernel`, for the kernel inclusion). -/
theorem etale_of_etale_kernel {S : Scheme.{u}} {B C : Over S} [GrpObj B] [GrpObj C] (ψ : B ⟶ C)
    [IsMonHom ψ] [Flat ψ.left] [LocallyOfFinitePresentation ψ.left]
    [Etale (kernelObject ψ).hom] : Etale ψ.left := by
  refine quotient_etale_of_etale_kernel (kernelInclusion ψ) ψ fun T a => ⟨fun ha => ?_, ?_⟩
  · have hb : (kernelPointsEquiv ψ T).symm ⟨a, ha⟩ ≫ kernelInclusion ψ = a :=
      congrArg Subtype.val ((kernelPointsEquiv ψ T).apply_symm_apply ⟨a, ha⟩)
    exact ⟨_, hb, fun c hc => (cancel_mono (kernelInclusion ψ)).mp (hc.trans hb.symm)⟩
  · rintro ⟨b, rfl, -⟩
    rw [Category.assoc, kernelInclusion_comp, MonObj.comp_one]

/-- If a monomorphism `i : K → A` represents the kernel of `φ` and `K` is connected, the kernel
of `φ` is connected: it is isomorphic to `K`. -/
theorem connectedSpace_kernel_of_iff {S : Scheme.{u}} {A B K : Over S} [GrpObj A] [GrpObj B]
    (φ : A ⟶ B) [IsMonHom φ] (i : K ⟶ A) [Mono i] [ConnectedSpace K.left]
    (h : ∀ (T : Over S) (a : T ⟶ A), a ≫ φ = 1 ↔ ∃! c : T ⟶ K, c ≫ i = a) :
    ConnectedSpace (kernelObject φ).left := by
  have hi : i ≫ φ = 1 := (h K i).mpr
    ⟨𝟙 K, Category.id_comp i, fun c hc => (cancel_mono i).mp (hc.trans (Category.id_comp i).symm)⟩
  have hu : (kernelPointsEquiv φ K).symm ⟨i, hi⟩ ≫ kernelInclusion φ = i :=
    congrArg Subtype.val ((kernelPointsEquiv φ K).apply_symm_apply ⟨i, hi⟩)
  obtain ⟨v, hv, -⟩ := (h _ (kernelInclusion φ)).mp (kernelInclusion_comp φ)
  have hvu : v ≫ (kernelPointsEquiv φ K).symm ⟨i, hi⟩ = 𝟙 _ := by
    apply (cancel_mono (kernelInclusion φ)).mp
    rw [Category.assoc, hu, hv, Category.id_comp]
  have : Surjective (v.left ≫ ((kernelPointsEquiv φ K).symm ⟨i, hi⟩).left) := by
    rw [← Over.comp_left, hvu, Over.id_left]
    infer_instance
  have := Surjective.of_comp v.left ((kernelPointsEquiv φ K).symm ⟨i, hi⟩).left
  exact Function.Surjective.connectedSpace
    (Scheme.Hom.surjective ((kernelPointsEquiv φ K).symm ⟨i, hi⟩).left) (Scheme.Hom.continuous _)

/-- **`m = φ ≫ ψ` through the quotient by a connected kernel** (splitlocal.tex l.14–24). Let `A`
be an abelian scheme over `S`, `m : A → A` a finite flat surjective homomorphism locally of finite
presentation, and `π : ker m → E` a surjective homomorphism onto a finite étale group scheme with
connected kernel `K`. The quotient `φ : A → B = A/K` by the finite locally free subgroup scheme
`K` (openai/math's `exists_abelian_scheme_quotient`) is finite, flat and surjective with kernel
`K`. As `m` kills `K`, `m = φ ≫ ψ` for a homomorphism `ψ` (`fpqc_group_hom_descent`). It is
finite as a proper map with finite fibres, flat by openai/math's `finite_surjective_groupHom_flat`,
and étale since its kernel is `E` (`etale_kernel_of_comp_eq`). -/
theorem exists_etaleFactor {S : Scheme.{u}} (A : Over S) [GrpObj A] [IsCommMonObj A]
    [Smooth A.hom] [IsProper A.hom] [GeometricallyConnected A.hom] (m : A ⟶ A) [IsMonHom m]
    [IsFinite m.left] [Flat m.left] [Surjective m.left] [LocallyOfFinitePresentation m.left]
    {E : Over S} [GrpObj E] [IsFinite E.hom] [Etale E.hom] (π : kernelObject m ⟶ E)
    [IsMonHom π] [Surjective π.left] [ConnectedSpace (kernelObject π).left] :
    ∃ (B : Over S) (_ : GrpObj B) (φ : A ⟶ B) (ψ : B ⟶ A), IsMonHom φ ∧ IsMonHom ψ ∧
      IsFinite φ.left ∧ Flat φ.left ∧ Surjective φ.left ∧ IsFinite ψ.left ∧ Etale ψ.left ∧
        φ ≫ ψ = m ∧ ConnectedSpace (kernelObject φ).left := by
  -- The kernel `G = ker m` and the map `π : G → E`.
  have : IsFinite (kernelObject m).hom := kernel_isFinite m
  have : Flat (kernelObject m).hom := kernel_flat m
  have : LocallyOfFinitePresentation (kernelObject m).hom := by
    rw [kernel_hom_eq_snd]
    exact MorphismProperty.of_isPullback (kernel_isPullback m) inferInstance
  have : IsFinite π.left := by
    have : IsFinite (π.left ≫ E.hom) := by
      rw [Over.w]
      infer_instance
    exact IsFinite.of_comp π.left E.hom
  -- A map from a flat scheme to an étale one is flat, as the diagonal of an étale morphism is
  -- (openai/math's `ComponentKernel.Lifts.flat_map_to_etale`, whose module is not compiled here).
  have : Flat π.left := by
    have : MorphismProperty.HasOfPostcompProperty (@Flat : MorphismProperty Scheme.{u}) @Etale := by
      erw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
      intro X Y g hg
      have : Etale g := hg
      exact inferInstanceAs (Flat (pullback.diagonal g))
    have hf : Flat (π.left ≫ E.hom) := by
      rw [Over.w]
      infer_instance
    exact MorphismProperty.of_postcomp (@Flat : MorphismProperty Scheme.{u}) π.left E.hom
      (inferInstance : Etale E.hom) hf
  have : LocallyOfFinitePresentation π.left := by
    refine locallyOfFinitePresentation_of_comp_of_finiteType (g := E.hom) ?_ inferInstance
    rw [Over.w]
    infer_instance
  have : EffectiveEpi π := EffectiveOverQuotient.affine_effective π
  -- The finite locally free subgroup scheme `K = ker π` of `A`.
  let i := kernelInclusion π ≫ kernelInclusion m
  have : Mono i := inferInstanceAs (Mono (_ ≫ _))
  have : IsMonHom i := inferInstanceAs (IsMonHom (_ ≫ _))
  have hi : IsClosedImmersion i.left := by
    -- The unit section of a separated group scheme is a closed immersion (openai/math's
    -- `Projective.LevelParameters.monoidUnit_closedImmersion`, whose module is not compiled here).
    have hη (X : Over S) [GrpObj X] [IsSeparated X.hom] : IsClosedImmersion η[X].left := by
      have : IsClosedImmersion (η[X].left ≫ X.hom) := by
        rw [Over.w]
        exact inferInstanceAs (IsClosedImmersion (𝟙 S))
      exact IsClosedImmersion.of_comp η[X].left X.hom
    have : IsClosedImmersion (kernelInclusion π).left :=
      MorphismProperty.of_isPullback (kernel_isPullback π).flip (hη E)
    have : IsClosedImmersion (kernelInclusion m).left :=
      MorphismProperty.of_isPullback (kernel_isPullback m).flip (hη A)
    exact inferInstanceAs (IsClosedImmersion ((kernelInclusion π).left ≫ (kernelInclusion m).left))
  have hK : FiniteLocallyFree (kernelObject π).hom := by
    refine ⟨kernel_isFinite π, kernel_flat π, ?_⟩
    rw [kernel_hom_eq_snd]
    exact MorphismProperty.of_isPullback (kernel_isPullback π) inferInstance
  -- The quotient `φ : A → A/K`.
  obtain ⟨B, φ, hφ, ⟨_, _, _⟩, _, hker, -⟩ :=
    exists_abelian_scheme_quotient S ⟨A⟩ (kernelObject π) i hi hK
  change A ⟶ B.toOver at φ
  -- `m` kills `K`, so `m = φ ≫ ψ`.
  obtain ⟨ψ, ⟨hψ, hφψ⟩, -⟩ := Epi.Construction.fpqc_group_hom_descent φ m fun T x hx => by
    obtain ⟨c, rfl, -⟩ := (hker T x).mp hx
    simp only [i, Category.assoc, kernelInclusion_comp, MonObj.comp_one]
  have : IsProper ψ.left := by
    have : IsProper (ψ.left ≫ A.hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp ψ.left A.hom
  have : IsFinite (φ.left ≫ ψ.left) := by
    rw [← Over.comp_left, hφψ]
    infer_instance
  have : IsFinite ψ.left := finite_of_proper_of_surjective_comp φ.left ψ.left
  have : Surjective (φ.left ≫ ψ.left) := by
    rw [← Over.comp_left, hφψ]
    infer_instance
  have : Surjective ψ.left := Surjective.of_comp φ.left ψ.left
  have : Flat ψ.left := finite_surjective_groupHom_flat ψ
  have : LocallyOfFinitePresentation ψ.left := by
    refine locallyOfFinitePresentation_of_comp_of_finiteType (g := A.hom) ?_ inferInstance
    rw [Over.w]
    infer_instance
  -- The kernel of `π` is the kernel of `φ`, restricted to `ker m`.
  have hπφ (T : Over S) (x : T ⟶ kernelObject m) :
      x ≫ π = 1 ↔ (x ≫ kernelInclusion m) ≫ φ = 1 := by
    rw [hker]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ : ∃ y : T ⟶ kernelObject π, y ≫ kernelInclusion π = x :=
        ⟨_, congrArg Subtype.val ((kernelPointsEquiv π T).apply_symm_apply ⟨x, hx⟩)⟩
      refine ⟨y, (Category.assoc _ _ _).symm, fun c hc => (cancel_mono i).mp ?_⟩
      rw [hc, Category.assoc]
    · rintro ⟨c, hc, -⟩
      have hc' : c ≫ kernelInclusion π = x :=
        (cancel_mono (kernelInclusion m)).mp ((Category.assoc _ _ _).trans hc)
      rw [← hc', Category.assoc, kernelInclusion_comp, MonObj.comp_one]
  have : Etale (kernelObject ψ).hom := etale_kernel_of_comp_eq φ ψ m hφψ π hπφ
  have : Etale ψ.left := etale_of_etale_kernel ψ
  exact ⟨B.toOver, inferInstance, φ, ψ, hφ, hψ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hφψ, connectedSpace_kernel_of_iff φ i hker⟩

/-- **Multiplication by `N` through the étale quotient of `𝒜[N]`** (splitlocal.tex l.14–24). Let
`A` be an abelian scheme over a henselian local ring `R` and `N > 0`. Then `[N] = φ ≫ ψ` with `φ`
a finite flat surjective homomorphism with connected kernel and `ψ` a finite étale homomorphism.
`[N]` is finite, flat and surjective (`torsionScheme_finite_flat`), and its kernel `G = A[N]` is
finite locally free; `φ` is the quotient by the connected component `G⁰`, the kernel of the étale
quotient `G → G^ét` of the connected–étale sequence (`Standard.exists_connected_etale_sequence`,
`exists_etaleFactor`). -/
theorem exists_etaleFactor_pow {R : Type} [CommRing R] [HenselianLocalRing R]
    (A : Over (Spec (.of R))) [GrpObj A] [IsCommMonObj A] [Smooth A.hom] [IsProper A.hom]
    [GeometricallyConnected A.hom] {N : ℕ} (hN : 0 < N) :
    ∃ (B : Over (Spec (.of R))) (_ : GrpObj B) (φ : A ⟶ B) (ψ : B ⟶ A), IsMonHom φ ∧
      IsMonHom ψ ∧ IsFinite φ.left ∧ Flat φ.left ∧ Surjective φ.left ∧ IsFinite ψ.left ∧
        Etale ψ.left ∧ φ ≫ ψ = (𝟙 A) ^ N ∧ ConnectedSpace (pullback φ η[B]).left := by
  have hT := (torsionScheme_finite_flat A N hN).1
  obtain ⟨_, _, _⟩ := multiplication_finite_flat A N hT
  have : Surjective ((𝟙 A) ^ N).left := multiplication_surjective A N hT
  have : IsMonHom ((𝟙 A) ^ N) := Epi.Construction.isMonHom_pow (𝟙 A) N
  have : IsCommMonObj (kernelObject ((𝟙 A) ^ N)) := kernelGroup_commutative _
  have : IsFinite (kernelObject ((𝟙 A) ^ N)).hom := kernel_isFinite _
  have : Flat (kernelObject ((𝟙 A) ^ N)).hom := kernel_flat _
  have : LocallyOfFinitePresentation (kernelObject ((𝟙 A) ^ N)).hom := by
    rw [kernel_hom_eq_snd]
    exact MorphismProperty.of_isPullback (kernel_isPullback _) inferInstance
  obtain ⟨E, _, π, _, _, _, _, _⟩ :=
    Standard.exists_connected_etale_sequence (kernelObject ((𝟙 A) ^ N))
  exact exists_etaleFactor A ((𝟙 A) ^ N) π

end AV

end SectionConjecture
