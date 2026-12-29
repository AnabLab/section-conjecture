import SectionConjecture.Standard.NonspecialDivisor
import SectionConjecture.Standard.PointHilbert.Family
import SectionConjecture.Standard.RelativePicFunctor
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SmoothFiber
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# The special fibre of a family over a local ring

Let `R` be a local ring with residue field `κ` and `u : Spec κ → Spec R` the closed point.

* `SpecialFibre.smoothAt`: for `𝒳 → Spec R` flat of finite presentation, a smooth point of the
  special fibre is a smooth point of `𝒳 → Spec R`;
* `SpecialFibre.h_fiber`: the cohomology of a line bundle on the fibre over the closed point, a
  scheme over `κ(closed point)`, is that on the special fibre, a scheme over `κ`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing OAI.NumberTheory.Transcendence

namespace SectionConjecture.SpecialFibre

variable {R : Type} [CommRing R] [IsLocalRing R]

variable (R) in
/-- The closed point `Spec κ → Spec R` of the spectrum of a local ring. -/
abbrev closedPt : Sp (ResidueField R) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (residue R))

/-- A point of `Spec R` with values in a field, concentrated at the closed point, factors through
the residue field. -/
lemma exists_factor {K : Type} [Field K] (i : Sp K ⟶ Spec (.of R))
    (h : i (closedPoint K) = closedPoint R) : ∃ a : Sp K ⟶ Sp (ResidueField R),
      i = a ≫ closedPt R := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* K, Sp.map φ = i := ⟨(Spec.preimage i).hom, Spec.map_preimage _⟩
  have h' : (maximalIdeal K).comap φ = maximalIdeal R := congrArg PrimeSpectrum.asIdeal h
  rw [maximalIdeal_eq_bot] at h'
  refine ⟨Sp.map (Ideal.Quotient.lift (maximalIdeal R) φ
    fun a ha ↦ (h'.symm ▸ ha : a ∈ Ideal.comap φ ⊥)), ?_⟩
  refine Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _)
  ext a
  rfl

/-- The fibre over the closed point is a base change of the special fibre. -/
lemma exists_isPullback_fiber {X X₀ : Scheme.{0}} (π : X ⟶ Spec (.of R)) {j : X₀ ⟶ X}
    {π₀ : X₀ ⟶ Sp (ResidueField R)} (sq : IsPullback j π₀ π (closedPt R)) {t : Spec (.of R)}
    (ht : t = closedPoint R) :
    ∃ (a : Sp ((Spec (.of R)).residueField t) ⟶ Sp (ResidueField R)) (v : π.fiber t ⟶ X₀),
      v ≫ j = π.fiberι t ∧ IsPullback v (π.fiberToSpecResidueField t) π₀ a := by
  obtain ⟨a, ha⟩ := exists_factor (R := R) (K := (Spec (.of R)).residueField t)
    ((Spec (.of R)).fromSpecResidueField t)
    ((Scheme.fromSpecResidueField_apply _ _).trans ht)
  have sqF : IsPullback (π.fiberι t) (π.fiberToSpecResidueField t) π (a ≫ closedPt R) :=
    ha ▸ IsPullback.of_hasPullback _ _
  refine ⟨a, sq.lift (π.fiberι t) (π.fiberToSpecResidueField t ≫ a)
    (sqF.w.trans (Category.assoc _ _ _).symm), sq.lift_fst .., ?_⟩
  exact IsPullback.of_right (h₁₂ := j) (h₂₂ := closedPt R) (v₁₃ := π)
    ((sq.lift_fst ..).symm ▸ sqF) (sq.lift_snd ..) sq

/-- A smooth point of the special fibre of a flat family is a smooth point of the family. -/
theorem smoothAt {X X₀ : Scheme.{0}} (π : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation π]
    [Flat π] {j : X₀ ⟶ X} {π₀ : X₀ ⟶ Sp (ResidueField R)} (sq : IsPullback j π₀ π (closedPt R))
    {x : X₀} (hx : π₀.SmoothAt x) : π.SmoothAt (j x) := by
  have : IsClosedImmersion (closedPt R) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hj : IsClosedImmersion j := MorphismProperty.of_isPullback sq.flip this
  obtain ⟨U, hxU, hU⟩ := hx.nhds
  obtain ⟨V, hV, hVU⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
  let V : X.Opens := ⟨V, hV⟩
  obtain rfl : j ⁻¹ᵁ V = U := TopologicalSpace.Opens.ext hVU
  -- the family over `V` has a smooth fibre over the closed point
  have sqV : IsPullback (j ∣_ V) ((j ⁻¹ᵁ V).ι ≫ π₀) (V.ι ≫ π) (closedPt R) :=
    (isPullback_morphismRestrict j V).paste_vert sq
  let y : V := ⟨j x, hxU⟩
  have hy : (V.ι ≫ π) y = closedPoint R := by
    change π (j x) = _
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact PrimeSpectrum.comap_residue R _
  obtain ⟨a, v, -, sqv⟩ := exists_isPullback_fiber (V.ι ≫ π) sqV hy
  exact (Scheme.Hom.smoothAt_of_smooth_fiber (V.ι ≫ π) y
    (MorphismProperty.of_isPullback sqv hU)).of_open

/-- The cohomology of a line bundle on the fibre over the closed point, computed on the special
fibre. -/
theorem h_fiber {X X₀ : Scheme.{0}} (π : X ⟶ Spec (.of R)) {j : X₀ ⟶ X}
    {π₀ : X₀ ⟶ Sp (ResidueField R)} [IsProper π₀] (sq : IsPullback j π₀ π (closedPt R)) (L : X.Pic)
    {t : Spec (.of R)}
    (ht : t = closedPoint R) (M : X₀.Line) (hM : X₀.pic M = j.picMap L) (i : ℤ) :
    ∃ N : (π.fiber t).Line,
      (π.fiber t).pic N = (π.fiberι t).picMap L ∧
      N.toMod.h (k := (Spec (.of R)).residueField t)
        (π.fiberToSpecResidueField t) i = M.toMod.h π₀ i := by
  obtain ⟨a, v, hv, sqv⟩ := exists_isPullback_fiber π sq ht
  refine ⟨v.lineMap M, ?_, ?_⟩
  · rw [← Scheme.Hom.picMap_pic, hM, Scheme.Hom.picMap_picMap, hv]
  · obtain ⟨φ, rfl⟩ : ∃ φ : ResidueField R →+* (Spec (.of R)).residueField t,
        Sp.map φ = a := ⟨(Spec.preimage a).hom, Spec.map_preimage _⟩
    have := QuasiCompact.compactSpace_of_compactSpace π₀
    have := quasiSeparatedSpace_of_quasiSeparated π₀
    exact (v.map𝒪.isBC_mapLine M).h_eq sqv (LineBundle.qc _) i

end SectionConjecture.SpecialFibre
