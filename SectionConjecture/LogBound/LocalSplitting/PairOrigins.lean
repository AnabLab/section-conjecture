import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.SolDense

/-!
# Varying the ground embedding on the pair chart

Trmark 119–141 and trchoice 46–60. Allow all complex embeddings of an
algebraic extension of the ground field. The resulting compact set of
origins can be thickened before drawing any of the retained points.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence Topology

variable {F k A : Type} [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
  [CommRing A] [Algebra F A] (σ : F →+* ℂ)

/-- All extensions of the fixed embedding form a compact family,
even for an infinite algebraic extension. -/
theorem compact_embeddings (k : Type) [Field k] [Algebra F k] [Algebra.IsAlgebraic F k] :
    IsCompact (Set.univ : Set (Sol σ k)) := by
  let f : F →ₐ[F] k := Algebra.ofId F k
  have hi : f.toRingHom.IsIntegral := fun a => Algebra.IsIntegral.isIntegral (R := F) a
  have : Subsingleton (Sol σ F) :=
    ⟨fun a b => Sol.ext fun x => (a.commutes x).trans (b.commutes x).symm⟩
  exact (Sol.proper_comp σ f hi).isCompact_preimage (Set.finite_univ.isCompact)

/-- The conjugates of one algebraic point in the affine chart.
For a point defined over k use its restriction of scalars to F. -/
theorem compact_origins (p : A →ₐ[F] k) :
    IsCompact (Set.range fun t : Sol σ k => t.comp p) := by
  rw [← Set.image_univ]
  exact (compact_embeddings σ k).image (Sol.continuous_comp p)

open AlgebraicGeometry in
private theorem finite_type_local [Algebra.FiniteType F A] :
    LocallyCompactSpace (Sol σ A) := by
  have : LocallyOfFiniteType (Sp.map (algebraMap F A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨n, _, i, w, hi⟩ := exists_isClosedImmersion_affineSpace (Sp.map (algebraMap F A))
  exact (((AffineSpace.anHomeomorph n _).isClosedEmbedding.comp
    (i.isClosedEmbedding_an w)).comp (Sol.ptHomeo _ _).isClosedEmbedding).locallyCompactSpace

/-- Even when k is an infinite algebraic extension of F, all conjugates
of the origin have a common compact neighbourhood in the pair chart.
Descend generators to F and use integrality over their F-algebra. -/
theorem compact_origin_nhds [Algebra k A] [IsScalarTower F k A] [Algebra.FiniteType k A]
    (p : A →ₐ[k] k) :
    ∃ P : Set (Sol σ A), IsCompact P ∧
      ∀ t : Sol σ k, P ∈ 𝓝 (t.comp (p.restrictScalars F)) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  let R := Algebra.adjoin F (s : Set A)
  have : Algebra.FiniteType F R := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have : LocallyCompactSpace (Sol σ R) := finite_type_local σ
  have hi : R.val.toRingHom.IsIntegral := by
    intro a
    change IsIntegral R a
    have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; exact Set.mem_univ a
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin hx⟩ : R))
    | algebraMap x =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) x).map
        (IsScalarTower.toAlgHom F k A)).tower_top
    | add _ _ _ _ hu hv => exact hu.add hv
    | mul _ _ _ _ hu hv => exact hu.mul hv
  have hp := Sol.proper_comp σ R.val hi
  obtain ⟨K, hK, hsub⟩ := exists_compact_superset
    ((compact_origins σ (p.restrictScalars F)).image hp.continuous)
  refine ⟨_, hp.isCompact_preimage hK, fun t => hp.continuous.continuousAt ?_⟩
  exact mem_interior_iff_mem_nhds.mp (hsub ⟨_, Set.mem_range_self t, rfl⟩)

/-- One working compact in the chart contains every lift of a
neighbourhood of the whole compact set of base points. -/
theorem compact_patch_set {Y Z : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {j : Sol σ A → Z} {f : Z → Y} (hj : IsOpenEmbedding j)
    (hf : IsProperMap f) {C : Set Y} (hC : IsCompact C) (hc : f ⁻¹' C ⊆ Set.range j) :
    ∃ P : Set (Sol σ A), IsCompact P ∧
      ∀ᶠ u in 𝓝ˢ C, ∀ z, f z = u → ∃ b ∈ P, j b = z := by
  have h : ∀ᶠ u in 𝓝ˢ C, ∀ z ∈ f ⁻¹' {u}, z ∈ Set.range j := by
    refine eventually_nhdsSet_iff_forall.mpr fun y hy =>
      hf.isClosedMap.eventually_nhds_fiber y ?_
    rintro z (rfl : f z = y)
    exact hj.isOpen_range.mem_nhds (hc hy)
  obtain ⟨K, ⟨hyK, hK⟩, hsub⟩ := hC.nhdsSet_basis_isCompact.eventually_iff.mp h
  have hi : f ⁻¹' K ⊆ Set.range j := fun z hz => hsub (show f z ∈ K from hz) z rfl
  refine ⟨j ⁻¹' (f ⁻¹' K), hj.isEmbedding.isCompact_iff.mpr ?_, ?_⟩
  · rw [Set.image_preimage_eq_of_subset hi]
    exact hf.isCompact_preimage hK
  filter_upwards [hyK] with u hu
  rintro z rfl
  obtain ⟨b, rfl⟩ := hi (show z ∈ f ⁻¹' K from hu)
  exact ⟨b, hu, rfl⟩

/-- For an étale chart in finitely many slots, use the same compact
neighbourhood at all complex embeddings, with no fixed ground place. -/
theorem compact_etale_origins [Algebra k A] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {I : Type} [Finite I] {w : I → A} (h : (MvPolynomial.aeval (R := k) w).toRingHom.Etale)
    (p : A →ₐ[k] k) :
    letI : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
    ∃ P : Set (Sol (algebraMap ℚ ℂ) A), IsCompact P ∧
      ∀ v : k →+* ℂ, P ∈ 𝓝 (Sol.equivAlgHom.symm (v.comp p.toRingHom).toRatAlgHom) := by
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  have : IsScalarTower ℚ k A := .of_algebraMap_eq fun _ => rfl
  let := (MvPolynomial.aeval (R := k) w).toRingHom.toAlgebra
  have := h.toAlgebra
  have : IsScalarTower k (MvPolynomial I k) A :=
    .of_algebraMap_eq fun c => (MvPolynomial.aeval_C w c).symm
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (S := MvPolynomial I k) inferInstance inferInstance
  obtain ⟨P, hP, hp⟩ := compact_origin_nhds (algebraMap ℚ ℂ) p
  exact ⟨P, hP, fun v => hp (Sol.equivAlgHom.symm v.toRatAlgHom)⟩

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
