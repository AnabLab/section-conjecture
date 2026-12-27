import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegralScheme
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.NumberTheory.PiExponent.Geometry.CurveMorphismFinite
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# Specializations of a function field point

For the components in manuscript Lemma 4.1 (§4, `splitlocal.tex`, lines 125–134),
we recognize a curve inside a scheme over a field by its generic point.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- A monomorphism from the spectrum of a function field of one variable to the generic
point of an integral scheme identifies its function field and gives dimension one.
This is the dimension calculation for the components in manuscript Lemma 4.1. -/
private theorem dim_eq_one_of_functionFieldPoint (hE : TauCeti.IsFunctionField k E)
    {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (η : Spec (.of E) ⟶ Z) [Mono η]
    (hη : η ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k E)))
    (hgen : η (closedPoint E) = genericPoint Z) : topologicalKrullDim Z = 1 := by
  let : Z.Over (Spec (.of k)) := ⟨p⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType p)
  have hfac : ∃ u : Z.functionField ⟶ .of E,
      Spec.map u ≫ Z.fromSpecStalk (genericPoint Z) = η := by
    unfold Scheme.functionField
    rw [← hgen]
    exact ⟨Scheme.stalkClosedPointTo η, Scheme.Spec_stalkClosedPointTo_fromSpecStalk η⟩
  obtain ⟨u, hu⟩ := hfac
  have : Mono (Spec.map u) := mono_of_mono_fac hu
  have : Surjective (Spec.map u) := ⟨Function.surjective_to_subsingleton _⟩
  have hbij := isIso_SpecMap_iff.mp (Flat.isIso_of_surjective_of_mono (Spec.map u))
  have hbase : CommRingCat.ofHom (algebraMap k Z.functionField) ≫ u =
      CommRingCat.ofHom (algebraMap k E) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Z.fromSpecStalk_genericPoint_comp_over (k := k), ← Category.assoc, hu]
    exact hη
  let e : Z.functionField ≃ₐ[k] E :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective u.hom hbij)
      fun c => congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of E => f c) hbase
  apply (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff k (X := Z)).mp
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (e.trdeg_eq.trans hE.trdeg_eq_one)

/-- On an integral curve, the generic point is the only point that is not closed.
This distinguishes the generic point of a component in manuscript Lemma 4.1. -/
private theorem isClosed_iff_ne_genericPoint_of_dim_one {Z : Scheme.{0}} [IsIntegral Z]
    (hdim : topologicalKrullDim Z = 1) (x : Z) :
    IsClosed ({x} : Set Z) ↔ x ≠ genericPoint Z := by
  refine ⟨?_, OAI.PiExponent.CurveMorphismFinite.isClosed_singleton_of_ne_genericPoint
    Z hdim.le x⟩
  rintro hc rfl
  have : Subsingleton Z := subsingleton_of_forall_eq (genericPoint Z) fun t =>
    (genericPoint_specializes t).mem_closed hc rfl
  have h := topologicalKrullDim_zero_of_discreteTopology Z
  rw [hdim] at h
  exact zero_lt_one.not_ge h

/-- Let `y : Spec E → Y` be a monomorphism over `k` with `E/k` a function field of one variable.
Among the specializations of its image point, precisely the strict specializations are closed.
This applies to each component of the special fibre in manuscript Lemma 4.1
(§4, `splitlocal.tex`, lines 125–134). -/
theorem isClosed_iff_ne_of_functionFieldPoint (hE : TauCeti.IsFunctionField k E)
    {Y : Scheme.{0}} (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (y : Spec (.of E) ⟶ Y) (hy : y ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k E)))
    (hmono : Mono y) (z : Y) (hz : y (closedPoint E) ⤳ z) :
    IsClosed ({z} : Set Y) ↔ z ≠ y (closedPoint E) := by
  have : IsIntegral y.image := by
    open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction in
    exact IntegralScheme.IntegralSchemeImage.integral y
  have : Mono y.toImage := mono_of_mono_fac y.toImage_imageι
  have hgen : y.toImage (closedPoint E) = genericPoint y.image :=
    (congrArg y.toImage (Subsingleton.elim _ _)).trans y.toImage.apply_genericPoint
  have hdim := dim_eq_one_of_functionFieldPoint hE (y.imageι ≫ q) y.toImage
    (by rw [Scheme.Hom.toImage_imageι_assoc, hy]) hgen
  have he : y.imageι (genericPoint y.image) = y (closedPoint E) := by
    rw [← hgen]
    exact congrArg (fun f => f (closedPoint E)) y.toImage_imageι
  have hi := y.imageι.isClosedEmbedding
  obtain ⟨x, rfl⟩ : z ∈ Set.range y.imageι := hz.mem_closed hi.isClosed_range ⟨_, he⟩
  rw [← he, ← Set.image_singleton, ← hi.isClosed_iff_image_isClosed, hi.injective.ne_iff]
  exact isClosed_iff_ne_genericPoint_of_dim_one hdim x

end SectionConjecture
