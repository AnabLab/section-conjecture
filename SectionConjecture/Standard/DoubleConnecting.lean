import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# A degree map via two connecting homomorphisms

The unramified Kummer calculation of geometric cohomology in draft §5
(`splitglobal.tex`, equation `eq:metrogeo`) uses the two short exact sequences for the
power map on units. This module isolates the connecting maps and their naturality.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {A B C Q : Type}
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction D A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction D B]
  [ContinuousSMul D B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction D C]
  [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction D Q]

local notation "H[" n "," M "]" => continuousCohomology n (ofDiscreteModule ℤ D M)

variable (S : DiscreteShortExact D A B C) (T : DiscreteShortExact D C B Q)

/-- The composite of the degree-zero and degree-one connecting maps, starting from
the subgroup of fixed elements of the last coefficient module. -/
noncomputable def doubleConnectingMap : H0 D Q →+ H[2,A] :=
  (S.delta 1).hom.toLinearMap.toAddMonoidHom.comp
    ((T.delta 0).hom.toLinearMap.toAddMonoidHom.comp
      (explicitH0IsoContinuousCohomology D Q).hom.hom.toLinearMap.toAddMonoidHom)

private theorem delta_one_injective (h₁ : Subsingleton H[1,B]) :
    Function.Injective (S.delta 1).hom := by
  refine (injective_iff_map_eq_zero (S.delta 1).hom).mpr fun c hc ↦ ?_
  obtain ⟨b, hb⟩ := (S.longExact_exact₃ 1 c).mp hc
  rw [← hb, Subsingleton.elim b 0]
  exact _root_.map_zero (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 1).hom

/-- The composite of the connecting maps is surjective when the middle coefficient
module has vanishing cohomology in degrees one and two. -/
theorem doubleConnectingMap_surjective (h₁ : Subsingleton H[1,B]) (h₂ : Subsingleton H[2,B]) :
    Function.Surjective (doubleConnectingMap S T) := by
  intro a
  obtain ⟨c, hc⟩ := (S.longExact_exact₁ 1 a).mp (Subsingleton.elim _ _)
  obtain ⟨q, hq⟩ := (T.longExact_exact₁ 0 c).mp (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
    (explicitH0IsoContinuousCohomology D Q).hom).surjective q
  exact ⟨x, by
    change S.delta 1 (T.delta 0 ((explicitH0IsoContinuousCohomology D Q).hom x)) = a
    rw [hx, hq, hc]⟩

/-- The kernel of the composite consists of the fixed elements admitting a fixed lift
along the projection of the second short exact sequence. -/
theorem ker_doubleConnectingMap (h₁ : Subsingleton H[1,B]) :
    (doubleConnectingMap S T).ker = (explicitCoeff0 D B T.projDistribMulActionHom).range := by
  ext x
  let eQ := explicitH0IsoContinuousCohomology D Q
  let eB := explicitH0IsoContinuousCohomology D B
  change S.delta 1 (T.delta 0 (eQ.hom x)) = 0 ↔
    ∃ b : H0 D B, explicitCoeff0 D B T.projDistribMulActionHom b = x
  rw [← _root_.map_zero (S.delta 1).hom, (delta_one_injective S h₁).eq_iff,
    T.longExact_exact₃ 0]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso eB.hom).surjective b
    have he := explicitH0Iso_coeffMap D B Q T.projDistribMulActionHom z
    exact ⟨z, (ConcreteCategory.bijective_of_isIso eQ.hom).injective (he.symm.trans hb)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨eB.hom z, explicitH0Iso_coeffMap D B Q T.projDistribMulActionHom z⟩

variable {R : Type} [AddCommGroup R]

/-- A surjective degree homomorphism on fixed elements with kernel the fixed lift
image identifies degree-two cohomology of the first kernel with the degree group. -/
noncomputable def doubleConnectingEquiv (h₁ : Subsingleton H[1,B]) (h₂ : Subsingleton H[2,B])
    (degree : H0 D Q →+ R) (hdegree : Function.Surjective degree)
    (hker : degree.ker = (explicitCoeff0 D B T.projDistribMulActionHom).range) :
    H[2,A] ≃ₗ[ℤ] R :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective (doubleConnectingMap S T)
      (doubleConnectingMap_surjective S T h₁ h₂)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq ((ker_doubleConnectingMap S T h₁).trans hker.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective degree hdegree))).toIntLinearEquiv

/-- The induced equivalence sends a double boundary to the degree of its fixed representative. -/
@[simp] theorem doubleConnectingEquiv_apply (h₁ : Subsingleton H[1,B]) (h₂ : Subsingleton H[2,B])
    (degree : H0 D Q →+ R) (hdegree : Function.Surjective degree)
    (hker : degree.ker = (explicitCoeff0 D B T.projDistribMulActionHom).range)
    (x : H0 D Q) :
    doubleConnectingEquiv S T h₁ h₂ degree hdegree hker (doubleConnectingMap S T x) = degree x := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (doubleConnectingMap S T)
    (doubleConnectingMap_surjective S T h₁ h₂)
  let e' := (QuotientAddGroup.quotientAddEquivOfEq
    ((ker_doubleConnectingMap S T h₁).trans hker.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective degree hdegree)
  change e' (e.symm (e (QuotientAddGroup.mk x))) = degree x
  rw [AddEquiv.symm_apply_apply]
  rfl

section Naturality
variable (φ : D →ₜ* D) (fA : A →+ A) (fB : B →+ B) (fC : C →+ C) (fQ : Q →+ Q)
    (hA : ∀ (d : D) (x : A), fA (φ d • x) = d • fA x)
    (hB : ∀ (d : D) (x : B), fB (φ d • x) = d • fB x)
    (hC : ∀ (d : D) (x : C), fC (φ d • x) = d • fC x)
    (hQ : ∀ (d : D) (x : Q), fQ (φ d • x) = d • fQ x)
    (hiS : ∀ a : A, fB (S.incl a) = S.incl (fA a))
    (hpS : ∀ b : B, fC (S.proj b) = S.proj (fB b))
    (hiT : ∀ c : C, fB (T.incl c) = T.incl (fC c))
    (hpT : ∀ b : B, fQ (T.proj b) = T.proj (fB b))

include hB hC hiS hpS hiT hpT in
/-- The double connecting map commutes with compatible pairs of an acting group map
and semilinear maps on the coefficient modules. -/
theorem doubleConnectingMap_map (x : H0 D Q) :
    _root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : D →* D) fA.toIntLinearMap hA)
      2 (doubleConnectingMap S T x) =
        doubleConnectingMap S T (explicitMap0 D Q (φ : D →* D) fQ hQ x) := by
  let a := _root_.ContinuousCohomology.map φ
    (ofDiscreteModulePair (φ : D →* D) fA.toIntLinearMap hA) 2
  let c := _root_.ContinuousCohomology.map φ
    (ofDiscreteModulePair (φ : D →* D) fC.toIntLinearMap hC) 1
  let q := _root_.ContinuousCohomology.map φ
    (ofDiscreteModulePair (φ : D →* D) fQ.toIntLinearMap hQ) 0
  let y := (explicitH0IsoContinuousCohomology D Q).hom x
  have hs := ConcreteCategory.congr_hom (S.delta_map S φ fA fB fC hA hB hC hiS hpS 1)
    (T.delta 0 y)
  have ht := ConcreteCategory.congr_hom (T.delta_map T φ fC fB fQ hC hB hQ hiT hpT 0) y
  have hq := explicitH0Iso_map D Q D Q φ fQ hQ x
  change a (S.delta 1 (T.delta 0 y)) = S.delta 1 (c (T.delta 0 y)) at hs
  change c (T.delta 0 y) = T.delta 0 (q y) at ht
  change q y = (explicitH0IsoContinuousCohomology D Q).hom
    (explicitMap0 D Q (φ : D →* D) fQ hQ x) at hq
  change a (S.delta 1 (T.delta 0 y)) =
    S.delta 1 (T.delta 0 ((explicitH0IsoContinuousCohomology D Q).hom
      (explicitMap0 D Q (φ : D →* D) fQ hQ x)))
  rw [hs, ht, hq]

include hB hC hiS hpS hiT hpT in
/-- A degree map preserved by a compatible pair induces an invariant equivalence on
degree-two cohomology. -/
theorem doubleConnectingEquiv_map (h₁ : Subsingleton H[1,B]) (h₂ : Subsingleton H[2,B])
    (degree : H0 D Q →+ R) (hdegree : Function.Surjective degree)
    (hker : degree.ker = (explicitCoeff0 D B T.projDistribMulActionHom).range)
    (hφ : ∀ x : H0 D Q, degree (explicitMap0 D Q (φ : D →* D) fQ hQ x) = degree x)
    (z : H[2,A]) :
    doubleConnectingEquiv S T h₁ h₂ degree hdegree hker
      (_root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : D →* D) fA.toIntLinearMap hA)
        2 z) = doubleConnectingEquiv S T h₁ h₂ degree hdegree hker z := by
  obtain ⟨x, rfl⟩ := doubleConnectingMap_surjective S T h₁ h₂ z
  rw [doubleConnectingMap_map S T φ fA fB fC fQ hA hB hC hQ hiS hpS hiT hpT,
    doubleConnectingEquiv_apply, doubleConnectingEquiv_apply, hφ]

end Naturality

end SectionConjecture.Standard
