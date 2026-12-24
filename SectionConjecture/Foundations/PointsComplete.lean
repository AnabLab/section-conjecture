import Mathlib.AlgebraicGeometry.Stalk
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.AbelianVarieties.GoodReductionGalois

/-!
# Completeness of points over a local ring

In the proof of Lemma 2.5 in §2, integral points of a good model converge by
completeness of the valuation ring. The reduction maps can take values in
quotients of a larger ring. We compare these maps using extension of scalars.
-/

open CategoryTheory AlgebraicGeometry

namespace SectionConjecture

/-- A sequence of points over a local ring lies in a single affine chart when
consecutive points agree after a local base change. The base changes identify
their closed points, and the preimage of an open neighborhood of that point
is the whole spectrum of the local ring. Used in the diagonal subsequence
argument of draft §2, intnorms.tex lines 427–429. -/
theorem exists_common_affine_congruent {R : Type} [CommRing R] [IsLocalRing R]
    {Y : Scheme.{0}} (f : ℕ → (Spec (.of R) ⟶ Y))
    {T : ℕ → Type} [∀ i, CommRing (T i)] [∀ i, IsLocalRing (T i)]
    (φ : ∀ i, R →+* T i) (hφ : ∀ i, IsLocalHom (φ i))
    (hf : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ f (i + 1) =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ f i) :
    ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ Y), Mono j ∧
      ∃ g : ℕ → (Spec (.of R) ⟶ Spec B), ∀ i, g i ≫ j = f i := by
  let c := IsLocalRing.closedPoint R
  have hstep (i : ℕ) : f (i + 1) c = f i c := by
    let u := CommRingCat.ofHom (φ i)
    let : IsLocalHom u.hom := hφ i
    let d := IsLocalRing.closedPoint (T i)
    have hu : Spec.map u d = c := Spec_closedPoint
    have h := congrArg (fun g : Spec (.of (T i)) ⟶ Y ↦ g d) (hf i)
    change f (i + 1) (Spec.map u d) = f i (Spec.map u d) at h
    rwa [hu] at h
  have hpoint (i : ℕ) : f i c = f 0 c := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hstep i).trans ih
  obtain ⟨B, j, hj, y, hy⟩ := Y.exists_Spec_apply_eq (f 0 c)
  have hc : f 0 c ∈ j.opensRange := ⟨y, hy⟩
  have hr (i : ℕ) : Set.range (f i) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    change f i x ∈ j.opensRange
    exact ((IsLocalRing.specializes_closedPoint x).map (f i).continuous).mem_open
      j.opensRange.2 (by rwa [hpoint i])
  exact ⟨B, j, inferInstance, (fun i ↦ IsOpenImmersion.lift j (f i) (hr i)),
    fun i ↦ IsOpenImmersion.lift_fac j (f i) (hr i)⟩

variable {R : Type} [CommRing R] {T : ℕ → Type} [∀ i, CommRing (T i)]
  (φ : ∀ i, R →+* T i)
  (hc : ∀ s : ℕ → R, (∀ i, φ i (s (i + 1)) = φ i (s i)) →
    ∃! a : R, ∀ i, φ i a = φ i (s i))

include hc

private theorem eq_of_all_reductions {x y : R} (h : ∀ i, φ i x = φ i y) : x = y :=
  (hc (fun _ ↦ y) (fun _ ↦ rfl)).unique h (fun _ ↦ rfl)

private theorem eq_of_all_spec_reductions {B : CommRingCat.{0}}
    {x y : Spec (.of R) ⟶ Spec B}
    (h : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ x =
        Spec.map (CommRingCat.ofHom (φ i)) ≫ y) : x = y := by
  obtain ⟨x, rfl⟩ := Spec.map_surjective x
  obtain ⟨y, rfl⟩ := Spec.map_surjective y
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext b
  apply eq_of_all_reductions φ hc
  intro i
  have hi := h i
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hi
  exact congrArg (fun z ↦ CommRingCat.Hom.hom z b) hi

private theorem exists_limit_affine {B : CommRingCat.{0}} (f : ℕ → (Spec (.of R) ⟶ Spec B))
    (hf : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ f (i + 1) =
        Spec.map (CommRingCat.ofHom (φ i)) ≫ f i) :
    ∃ g : Spec (.of R) ⟶ Spec B, ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ g =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ f i := by
  choose u hu using fun i ↦ Spec.map_surjective (f i)
  have he (b : B) : ∀ i, φ i ((u (i + 1)).hom b) = φ i ((u i).hom b) := by
    intro i
    have hi := hf i
    rw [← hu (i + 1), ← hu i, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hi
    exact congrArg (fun z ↦ CommRingCat.Hom.hom z b) hi
  choose v hv using fun b : B ↦ (hc (fun i ↦ (u i).hom b) (he b)).exists
  let a : B →+* R :=
    { toFun := v
      map_one' := eq_of_all_reductions φ hc fun i ↦ by rw [hv, (u i).hom.map_one]
      map_zero' := eq_of_all_reductions φ hc fun i ↦ by simp only [hv, map_zero]
      map_add' := fun x y ↦ eq_of_all_reductions φ hc fun i ↦ by simp only [map_add, hv]
      map_mul' := fun x y ↦ eq_of_all_reductions φ hc fun i ↦ by simp only [map_mul, hv] }
  refine ⟨Spec.map (CommRingCat.ofHom a), fun i ↦ ?_⟩
  rw [← hu i, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  ext b
  exact hv b i

variable [IsLocalRing R] [∀ i, IsLocalRing (T i)]

/-- A sequence of points of a scheme over an affine base has a limit if it agrees
successively after each of a family of local ring maps and scalars have unique limits.
The common closed point lets us work in a single affine chart, as in the proof of §2,
Lemma 2.5. -/
theorem exists_limit_congruent (hφ : ∀ i, IsLocalHom (φ i))
    {Y : Scheme.{0}} {B : CommRingCat.{0}} (π : Y ⟶ Spec B)
    (b : Spec (.of R) ⟶ Spec B) (f : ℕ → (Spec (.of R) ⟶ Y))
    (hb : ∀ i, f i ≫ π = b)
    (hf : ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ f (i + 1) =
        Spec.map (CommRingCat.ofHom (φ i)) ≫ f i) :
    ∃ g : Spec (.of R) ⟶ Y, g ≫ π = b ∧ ∀ i, Spec.map (CommRingCat.ofHom (φ i)) ≫ g =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ f i := by
  obtain ⟨C, j, hj, u, hu⟩ := exists_common_affine_congruent f φ hφ hf
  obtain ⟨v, hv⟩ := exists_limit_affine φ hc u (fun i ↦ by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, hu, hu, hf])
  have he (i : ℕ) : Spec.map (CommRingCat.ofHom (φ i)) ≫ v ≫ j =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ f i := by
    rw [← Category.assoc, hv, Category.assoc, hu]
  refine ⟨v ≫ j, eq_of_all_spec_reductions φ hc ?_, he⟩
  intro i
  rw [← Category.assoc, he, Category.assoc, hb]

end SectionConjecture

namespace SectionConjecture

variable {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
  {A : SAV.AbVar K} {O : ValuationSubring K} (𝒜 : A.GoodModel O)
  {V : ValuationSubring E} {W : ValuationSubring Ω}

private theorem genericPoint_map_algHom (e : E →ₐ[K] Ω)
    (h : e.toRingHom.comp ((algebraMap K E).comp (algebraMap O K)) =
      (algebraMap K Ω).comp (algebraMap O K)) (x : A.Point E) :
    𝒜.genericPoint (A.map e x) = 𝒜.pointMap e.toRingHom h (𝒜.genericPoint x) := by
  change Additive.ofMul (SAV.AbVar.GoodModel.specGeneric O Ω ≫
      ((Over.mapPullbackAdj _).homEquiv _ _).symm
        ((SAV.specMap e ≫ Additive.toMul x) ≫ 𝒜.generic.inv)) =
    Additive.ofMul (specOverMap _ _ ≫ SAV.AbVar.GoodModel.specGeneric O E ≫ _)
  rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
    ← Category.assoc]
  congr 2

/-- Extending a field-valued point and reducing modulo an ideal is evaluation
of its integral lift along the induced map to the quotient of the larger
valuation ring. This is the comparison of reductions in draft §2, `lem:bounded`. -/
theorem _root_.SAV.AbVar.GoodModel.reductionMod_map_extension
    (hV : V.comap (algebraMap K E) = O) (hW : W.comap (algebraMap K Ω) = O)
    (e : E →ₐ[K] Ω) (j : V →+* W) (hj : ∀ t : V, (j t : Ω) = e (t : E))
    (I : Ideal W) (x : A.Point E) :
    (Additive.toMul (𝒜.reductionMod hW I (A.map e x))).left =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp j)) ≫
        (Additive.toMul ((𝒜.integralPointEquiv hV).symm (𝒜.genericPoint x))).left := by
  have hjO : j.comp (integralMap hV) = integralMap hW :=
    RingHom.ext fun t ↦ Subtype.ext ((hj _).trans (e.commutes (t : K)))
  have heO : e.toRingHom.comp ((algebraMap K E).comp (algebraMap O K)) =
      (algebraMap K Ω).comp (algebraMap O K) :=
    RingHom.ext fun t ↦ e.commutes (t : K)
  have hjE : (algebraMap W Ω).comp j = e.toRingHom.comp (algebraMap V E) :=
    RingHom.ext hj
  have hres (y : 𝒜.PointOf (integralMap hV)) :
      𝒜.restrictGeneric hW (𝒜.pointMap j hjO y) =
        𝒜.pointMap e.toRingHom heO (𝒜.restrictGeneric hV y) := by
    unfold SAV.AbVar.GoodModel.restrictGeneric
    rw [pointMap_pointMap, pointMap_pointMap]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((algebraMap W Ω).comp j)) ≫
        (Additive.toMul y).left =
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap V E))) ≫
        (Additive.toMul y).left
    rw [hjE]
  have hlift :
      (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map e x)) =
        𝒜.pointMap j hjO ((𝒜.integralPointEquiv hV).symm (𝒜.genericPoint x)) := by
    apply (𝒜.integralPointEquiv hW).injective
    rw [AddEquiv.apply_symm_apply, genericPoint_map_algHom 𝒜 e heO]
    change _ = 𝒜.restrictGeneric hW _
    rw [hres]
    congr 1
    exact ((𝒜.integralPointEquiv hV).apply_symm_apply (𝒜.genericPoint x)).symm
  change (Additive.toMul (𝒜.pointMap (Ideal.Quotient.mk I) rfl
    ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint (A.map e x))))).left = _
  rw [hlift, pointMap_pointMap]
  rfl

end SectionConjecture
