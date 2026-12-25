import SectionConjecture.Standard.RelativePicFunctor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Changing the parameter scheme of the relative Picard functor

Lemmas on `RelPic.changeParam`, `RelPic.specializeLine` and `RelPic.normalize`, used for the open
chart `RelPic.exists_isOpenChart_of_isUniversalDivisor` in `RelativePicChart.lean`:

* `RelPic.specializeLine_id`: pulling back along the identity;
* `RelPic.changeParam_comp`: `changeParam` is compatible with composition;
* `RelPic.isPullback_changeParam`: `𝒳 ×_S T′ → 𝒳 ×_S T` is the base change of `f : T′ → T`;
* `RelPic.normalize_eq_normalize_iff`: two families have the same normalization exactly when
  they differ by a class from the parameter scheme.

For Riemann–Roch on the fibres (`RelPic.IsRelDivisor.hasFibreH_zero_one`), it also compares the
fibres of `𝒳` over field points:

* `RelPic.topologicalKrullDim_pullback_eq_fiber`: the base change of `f : X → B` along a field
  point `Spec K → B` has the dimension of the fibre of `f` at the image point;
* `RelPic.h_lineMap_eq_of_isIso`, `RelPic.h_free_eq_of_isPullback`: `h^i` does not depend on the
  choice of the fibre product;
* `RelPic.isPullback_baseChange_of_isPullback`: a fibre over a point of `S` that factors through
  `B : Spec K → S` is a fibre of `𝒳 ×_S Spec K`;
* `RelPic.exists_eq_sp_map_comp_residue_or_fractionRing`: a field point of the spectrum of a
  discrete valuation ring factors through the closed or the generic point.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

variable {S : Scheme.{0}} (𝒳 : SFT S) {T U V : Over S}

/-- Pulling a family back along the identity of the parameter scheme does not change it. -/
@[simp] lemma specializeLine_id (L : Lines 𝒳 T) : specializeLine 𝒳 (𝟙 T) L = L := by
  rw [specializeLine, show changeParam 𝒳 (𝟙 T) = 𝟙 _ from pullback.hom_ext (by simp) (by simp)]
  simp

/-- `changeParam` is compatible with composition. -/
lemma changeParam_comp (f : T ⟶ U) (g : U ⟶ V) :
    changeParam 𝒳 (f ≫ g) = changeParam 𝒳 f ≫ changeParam 𝒳 g :=
  pullback.hom_ext (by simp) (by simp)

/-- The map `𝒳 ×_S T → 𝒳 ×_S U` induced by `f : T → U` is the base change of `f`. -/
lemma isPullback_changeParam (f : T ⟶ U) :
    IsPullback (changeParam 𝒳 f) (pullback.snd 𝒳.π T.hom) (pullback.snd 𝒳.π U.hom) f.left :=
  IsPullback.of_right (by simpa using IsPullback.of_hasPullback 𝒳.π T.hom)
    (changeParam_snd 𝒳 f) (IsPullback.of_hasPullback 𝒳.π U.hom)

/-! ### Fibres over field points -/

/-- For `f : X → B` locally of finite type, the base change of `f` along a field point
`j : Spec K → B` has the dimension of the fibre of `f` at the image of `j`: it is the base change
of that fibre along `κ(j) → K` (TauCeti's `topologicalKrullDim_pullback_Spec_map_of_field`). -/
theorem topologicalKrullDim_pullback_eq_fiber {X B : Scheme.{0}} (f : X ⟶ B)
    [LocallyOfFiniteType f] {K : Type} [Field K] (j : Spec (.of K) ⟶ B) :
    topologicalKrullDim (pullback f j : Scheme) =
      topologicalKrullDim (f.fiber (j (IsLocalRing.closedPoint K))) := by
  let := (B.descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (j (IsLocalRing.closedPoint K))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f _) inferInstance
  have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
    (K := B.residueField (j (IsLocalRing.closedPoint K))) (L := K)
    (f.fiberToSpecResidueField (j (IsLocalRing.closedPoint K)))
  have e := IsHomeomorph.topologicalKrullDim_eq _ (pullbackLeftPullbackSndIso f
    (B.fromSpecResidueField (j (IsLocalRing.closedPoint K)))
    (Spec.map (CommRingCat.ofHom (algebraMap (B.residueField (j (IsLocalRing.closedPoint K)))
      K)))).hom.homeomorph.isHomeomorph
  have hj := (Scheme.SpecToEquivOfField K B).symm_apply_apply j
  conv_lhs => rw [← hj]
  exact e.symm.trans h

/-- `h^i` of a line bundle does not change along an isomorphism `e : Y₁ ≅ Y₂` over `Spec k`. -/
theorem h_lineMap_eq_of_isIso {k : Type} [Field k] {Y₁ Y₂ : Scheme.{0}} (e : Y₁ ⟶ Y₂) [IsIso e]
    {g₁ : Y₁ ⟶ Sp k} {g₂ : Y₂ ⟶ Sp k} (h : e ≫ g₂ = g₁) [CompactSpace Y₂]
    [QuasiSeparatedSpace Y₂] (M : Y₂.Line) (i : ℤ) :
    ModSh.h (e.lineMap M).toMod g₁ i = ModSh.h M.toMod g₂ i := by
  have : IsIso (Sp.map (RingHom.id k)) := by rw [Sp.map_id]; infer_instance
  exact (e.map𝒪.isBC_mapLine M).h_eq
    (IsPullback.of_horiz_isIso ⟨by rw [Sp.map_id, Category.comp_id, h]⟩) M.qc i

/-- `h^i(𝒪)` of the fibre of `f : Y → B` over a field point `x : Spec k → B` does not depend on
the choice of the fibre product. -/
theorem h_free_eq_of_isPullback {k : Type} [Field k] {Y Y₁ Y₂ B : Scheme.{0}} {f : Y ⟶ B}
    {x : Sp k ⟶ B} {q₁ : Y₁ ⟶ Y} {g₁ : Y₁ ⟶ Sp k} (sq₁ : IsPullback q₁ g₁ f x)
    {q₂ : Y₂ ⟶ Y} {g₂ : Y₂ ⟶ Sp k} (sq₂ : IsPullback q₂ g₂ f x) [CompactSpace Y₂]
    [QuasiSeparatedSpace Y₂] (i : ℤ) :
    (RingSh.free Y₁.𝒪 Unit).h g₁ i = (RingSh.free Y₂.𝒪 Unit).h g₂ i := by
  have : IsIso (Sp.map (RingHom.id k)) := by rw [Sp.map_id]; infer_instance
  have fsq : IsPullback (sq₁.isoIsPullback _ _ sq₂).hom g₁ g₂ (Sp.map (RingHom.id k)) :=
    IsPullback.of_horiz_isIso ⟨by rw [Sp.map_id, Category.comp_id,
      IsPullback.isoIsPullback_hom_snd]⟩
  rw [← (ModSh.pbFree Unit (sq₁.isoIsPullback _ _ sq₂).hom).h_eq]
  exact ModSh.h_pb fsq (RingSh.qc_free _ Unit) i

/-- If the field point `y : Spec k → S` factors as `Spec k → Spec K → S` through `B`, the fibre
of `𝒳` over `y` is also the fibre of `𝒳 ×_S Spec K` over `Spec k → Spec K`. -/
theorem isPullback_baseChange_of_isPullback {k K : Type} [Field k] [Field K] {Y : Scheme.{0}}
    {q : Y ⟶ 𝒳.X} {g : Y ⟶ Sp k} {y : Sp k ⟶ S} (sq : IsPullback q g 𝒳.π y) (B : Sp K ⟶ S)
    (ψ : K →+* k) (hy : y = Sp.map ψ ≫ B) :
    IsPullback (pullback.lift q (g ≫ Sp.map ψ) (by rw [sq.w, hy, Category.assoc]))
      g (𝒳.baseChange B).π (Sp.map ψ) :=
  IsPullback.of_right (by rw [pullback.lift_fst, ← hy]; exact sq) (pullback.lift_snd ..)
    (IsPullback.of_hasPullback 𝒳.π B)

/-- A field point `y : Spec k → Spec R` of the spectrum of a discrete valuation ring `R` factors
through the closed point `Spec κ → Spec R` (when `R → k` kills the maximal ideal) or through the
generic point `Spec (Frac R) → Spec R` (when `R → k` is injective). -/
theorem exists_eq_sp_map_comp_residue_or_fractionRing {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k : Type} [Field k] (y : Sp k ⟶ Spec (.of R)) :
    (∃ ψ : IsLocalRing.ResidueField R →+* k,
      y = Sp.map ψ ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ∨
    ∃ ψ : FractionRing R →+* k,
      y = Sp.map ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* k, Sp.map φ = y := ⟨Sp.pre y, Sp.map_pre y⟩
  by_cases h0 : RingHom.ker φ = ⊥
  · have hinj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr h0
    refine Or.inr ⟨IsFractionRing.lift hinj, ?_⟩
    rw [show Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) =
      Sp.map (algebraMap R (FractionRing R)) from rfl, ← Sp.map_comp]
    congr 1
    exact RingHom.ext fun a ↦ (IsFractionRing.lift_algebraMap hinj a).symm
  · have hm : RingHom.ker φ = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal h0)
    have : IsLocalHom φ := ⟨fun a ha ↦ by
      by_contra hn
      have h : a ∈ RingHom.ker φ := by
        rw [hm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact hn
      rw [RingHom.mem_ker] at h
      exact not_isUnit_zero (h ▸ ha)⟩
    refine Or.inl ⟨IsLocalRing.ResidueField.lift φ, ?_⟩
    rw [show Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) =
      Sp.map (IsLocalRing.residue R) from rfl, ← Sp.map_comp,
      IsLocalRing.ResidueField.lift_comp_residue]

variable (s : SFT.base S ⟶ 𝒳)

/-- Two families on `𝒳 ×_S T` have the same normalization along `s` exactly when they differ by
the pullback of a class on `T`. -/
lemma normalize_eq_normalize_iff {L L' : Lines 𝒳 T} :
    normalize 𝒳 s L = normalize 𝒳 s L' ↔ ∃ N : T.left.Pic, L' = L + twist 𝒳 N := by
  constructor
  · intro h
    refine ⟨atBase 𝒳 s L' - atBase 𝒳 s L, ?_⟩
    rw [normalize_apply, normalize_apply] at h
    calc L' = (L' - twist 𝒳 (atBase 𝒳 s L')) + twist 𝒳 (atBase 𝒳 s L') := by abel
      _ = (L - twist 𝒳 (atBase 𝒳 s L)) + twist 𝒳 (atBase 𝒳 s L') := by rw [h]
      _ = L + twist 𝒳 (atBase 𝒳 s L' - atBase 𝒳 s L) := by rw [map_sub]; abel
  · rintro ⟨N, rfl⟩
    rw [map_add, normalize_apply 𝒳 s (twist 𝒳 N), atBase_twist, sub_self, add_zero]

end SectionConjecture.RelPic
