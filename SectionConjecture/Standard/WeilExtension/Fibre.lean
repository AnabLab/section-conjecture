import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

/-!
# Generalizations in the fibres of a scheme over a discrete valuation ring
-/

noncomputable section

namespace SectionConjecture.WeilExtension

universe u

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

/-- Every point of a smooth scheme over a DVR is a specialization in its fibre of a point of
codimension at most one. This gives the fibrewise density condition in *Néron Models*, §4.4,
Theorem 1, for an open containing the points of codimension at most one. -/
theorem exists_generalization_of_coheight_le_one {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of R)) [Smooth p] (z : Z) :
    ∃ t : Z, t ⤳ z ∧ p t = p z ∧ Order.coheight t ≤ 1 := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherianRing Γ(Z, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let pz := hV.primeIdealOf ⟨z, hzV⟩
  let a := specSectionScalarMap p V
  have ha : Spec.map (CommRingCat.ofHom a) = hV.fromSpec ≫ p :=
    specSectionScalarMap_fromSpec p V hV
  let basePrime := PrimeSpectrum.comap a pz
  let I := basePrime.asIdeal.map a
  have hI : I ≤ pz.asIdeal := Ideal.map_le_iff_le_comap.mpr le_rfl
  obtain ⟨q, hq, hqz⟩ := Ideal.exists_minimalPrimes_le hI
  let t : Spec Γ(Z, V) := ⟨q, hq.isPrime⟩
  have htbase : PrimeSpectrum.comap a t = basePrime := by
    apply PrimeSpectrum.ext
    exact le_antisymm (Ideal.comap_mono (f := a) hqz) (Ideal.map_le_iff_le_comap.mp hq.le)
  refine ⟨hV.fromSpec t, ?_, ?_, ?_⟩
  · have htz : t ⤳ pz := (PrimeSpectrum.le_iff_specializes t pz).mp hqz
    simpa only [pz, hV.fromSpec_primeIdealOf] using htz.map hV.fromSpec.continuous
  · have h : (hV.fromSpec ≫ p) t = (hV.fromSpec ≫ p) pz := by
      rw [← ha]
      exact htbase
    change p (hV.fromSpec t) = p (hV.fromSpec pz) at h
    simpa only [pz, hV.fromSpec_primeIdealOf] using h
  · have : I.IsPrincipal := (IsPrincipalIdealRing.principal basePrime.asIdeal).map_ringHom a
    rw [coheight_eq_of_isOpenImmersion hV.fromSpec, ← idealHeight_eq_coheight]
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I q hq

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency.types false in
/-- A generalization in a fibre lifts to a generalization of the diagonal point with
first coordinate fixed. -/
theorem exists_pair_generalization {S Z : Scheme.{u}} (p : Z ⟶ S) {z t : Z}
    (htz : t ⤳ z) (hp : p t = p z) :
    ∃ w : ↑(pullback p p), w ⤳ pullback.diagonal p z ∧
      pullback.fst p p w = z ∧ pullback.snd p p w = t := by
  let first : pullback p p ⟶ Z := pullback.fst p p
  let second : pullback p p ⟶ Z := pullback.snd p p
  let q : first.fiber z ⟶ p.fiber (p z) :=
    pullback.map _ _ _ _ second (Spec.map (p.residueFieldMap z)) p pullback.condition (by simp)
  have hq : q ≫ p.fiberι (p z) = first.fiberι z ≫ second := pullback.lift_fst ..
  have hq_apply (x : first.fiber z) : p.fiberι (p z) (q x) = second (first.fiberι z x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hq]
  have hPullback := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback p p).flip z
  have : Flat q := MorphismProperty.of_isPullback hPullback.flip inferInstance
  have hd : first (pullback.diagonal p z) = z := by
    change pullback.fst p p (pullback.diagonal p z) = z
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
    rfl
  let v : first.fiber z := (first.fiberHomeo z).symm ⟨pullback.diagonal p z, hd⟩
  have hv : first.fiberι z v = pullback.diagonal p z := first.fiberι_fiberHomeo_symm z _
  let y : p.fiber (p z) := (p.fiberHomeo (p z)).symm ⟨t, hp⟩
  have hy : p.fiberι (p z) y = t := p.fiberι_fiberHomeo_symm (p z) _
  have hvz : p.fiberι (p z) (q v) = z := by
    rw [hq_apply, hv]
    change pullback.snd p p (pullback.diagonal p z) = z
    rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
    rfl
  have hyv : y ⤳ q v := by
    apply (p.fiberι (p z)).isEmbedding.specializes_iff.mp
    rwa [hy, hvz]
  obtain ⟨w, hw, hqw⟩ := Flat.generalizingMap q hyv
  refine ⟨first.fiberι z w, ?_, (first.fiberHomeo z w).property, ?_⟩
  · simpa only [hv] using hw.map (first.fiberι z).continuous
  · change second (first.fiberι z w) = t
    rw [← hq_apply, hqw, hy]

end SectionConjecture.WeilExtension
