import SectionConjecture.Phase2.AllHigh.LinearAlgebra
import SectionConjecture.Phase2.AllHigh.GenericRanks
import SectionConjecture.Phase2.AllHigh.ReducedImage
import SectionConjecture.Phase2.AllHigh.EndDerivative
import SectionConjecture.Phase2.AllHigh.TangentImage

/-! # Generic rank of an endomorphism restricted to an irreducible subvariety -/

set_option autoImplicit false

open SAV CategoryTheory AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic
namespace SectionConjecture.Phase2.AllHigh
open AV HighProjection Module

private theorem tangent_dimension {A : AbVar ℂ} (D : Closeds A.sch.left)
    [IsIntegral (reducedClosedSubscheme D)] (a : (reducedClosedSubscheme D).pt ℂ)
    (hs : (reducedClosedStructureMap A.sch.hom D).SmoothAt a.support) :
    (finrank ℂ ((reducedClosedStructureMap A.sch.hom D).Tangent a) : WithBot ℕ∞) =
      topologicalKrullDim (D : Set A.sch.left) := by
  let π := reducedClosedStructureMap A.sch.hom D
  have : LocallyOfFiniteType π := reducedClosedStructureMap_locallyOfFiniteType _ _
  obtain ⟨e, _⟩ := exists_reducedClosedHomeomorph D
  rw [hs.finrank_tangent, hs.rdim_eq_of_irreducible]
  exact e.isHomeomorph.topologicalKrullDim_eq e

/-- Generic rank for one endomorphism on a single irreducible factor, §3 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lem:ax-product`
(`03-tangent.tex`, lines 218–222).

Apply generic smoothness to the map from the smooth locus of `Z` to the smooth locus
of its image, in characteristic zero. Translation identifies the differential with
`lieEnd f`, so its kernel on the tangent space has dimension the relative dimension. -/
theorem exists_open_endomorphism_rank {A : AbVar ℂ} {Z : Set A.sch.left} (hZ : IsClosed Z)
    (hZi : IsIrreducible Z) (f : endRing A) :
    ∃ U : Set Z, IsOpen U ∧ U.Nonempty ∧
      ∀ (z : A.Point ℂ) (hz : image z ∈ Z), (⟨image z, hz⟩ : Z) ∈ U →
        IsSmoothPoint Z z ∧ finrank ℂ (tangentSpaceAt Z z ⊓ LinearMap.ker (lieEnd f) :
          Submodule ℂ (LieC A)) + dimN (act (rep f) '' Z) ≤ dimN Z := by
  let D : Closeds A.sch.left := ⟨Z, hZ⟩
  let F : Closeds A.sch.left := ⟨act (rep f) '' Z, act_isClosedMap (rep f) _ hZ⟩
  let π := reducedClosedStructureMap A.sch.hom D
  let ρ := reducedClosedStructureMap A.sch.hom F
  have hFi : IsIrreducible (F : Set A.sch.left) := isIrreducible_act (rep f) hZi
  have : IsIntegral (reducedClosedSubscheme D) := isIntegral_reducedClosedSubscheme hZi
  have : IsIntegral (reducedClosedSubscheme F) := isIntegral_reducedClosedSubscheme hFi
  have : LocallyOfFiniteType π := reducedClosedStructureMap_locallyOfFiniteType _ _
  have : LocallyOfFiniteType ρ := reducedClosedStructureMap_locallyOfFiniteType _ _
  obtain ⟨ψ, hψ, hsurj⟩ := exists_reducedClosed_map (act (rep f)) D F rfl
  have : IsDominant ψ := ⟨hsurj.denseRange⟩
  have hπ : ψ ≫ ρ = π := by
    change ψ ≫ reducedClosedSubschemeι F ≫ A.sch.hom = reducedClosedSubschemeι D ≫ A.sch.hom
    rw [← Category.assoc, hψ, Category.assoc, act, Over.w]
  obtain ⟨V, ho, hn, hv⟩ := exists_open_smooth_dominant ψ π ρ hπ
  obtain ⟨e, he⟩ := exists_reducedClosedHomeomorph D
  refine ⟨e '' V, e.isOpenMap _ ho, hn.image e, ?_⟩
  rintro z hz ⟨p, hp, hpz⟩
  obtain ⟨a, ha⟩ := exists_reducedClosed_point D z hz
  have hap : a.support = p := by
    apply (reducedClosedSubschemeι D).isClosedEmbedding.injective
    have him : (schemePt z).support = image z :=
      congrArg (Additive.toMul z).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
    change ((reducedClosedSubschemeι D).pt a).support = _
    rw [ha, him, ← he, hpz]
  obtain ⟨hs, hsD, hsF⟩ := hv a.support (hap.symm ▸ hp)
  have hy : (reducedClosedSubschemeι F).pt (ψ.pt a) = schemePt (hom f z) := by
    rw [← Scheme.pt.pt_comp, hψ, Scheme.pt.pt_comp, ha, act_schemePt]
  obtain ⟨i, hi⟩ := exists_tangentSpaceAt_equiv_reduced D z a ha
  obtain ⟨j, hj⟩ := exists_tangentSpaceAt_equiv_reduced F (hom f z) (ψ.pt a) hy
  have hdim : (finrank ℂ (tangentSpaceAt Z z) : WithBot ℕ∞) = topologicalKrullDim Z := by
    change (finrank ℂ (tangentSpaceAt (D : Set A.sch.left) z) : WithBot ℕ∞) = _
    rw [← i.finrank_eq]
    exact tangent_dimension D a hsD
  have hdim' : finrank ℂ (tangentSpaceAt (F : Set A.sch.left) (hom f z)) =
      dimN (F : Set A.sch.left) := by
    rw [← j.finrank_eq]
    exact_mod_cast (tangent_dimension F (ψ.pt a) hsF).trans (dimN_eq hFi).symm
  have hle := tangent_le_map_of_smooth f z hψ hπ hs i j hi hj
  have hn : dimN Z = finrank ℂ (tangentSpaceAt Z z) := by
    exact_mod_cast (dimN_eq hZi).trans hdim.symm
  refine ⟨⟨hz, hdim⟩, ?_⟩
  rw [hn, add_comm, ← (lieEnd f).finrank_map_add_finrank_inf_ker (tangentSpaceAt Z z)]
  exact Nat.add_le_add_right (hdim'.symm.trans_le (Submodule.finrank_mono hle)) _

end SectionConjecture.Phase2.AllHigh
