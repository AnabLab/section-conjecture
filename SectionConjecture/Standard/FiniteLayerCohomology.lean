import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso

/-!
# Degree-two cohomology of units from finite Galois layers

The degree-two finite-quotient comparison expresses every continuous class
as an inflation from the group cohomology of a finite Galois layer.
-/

noncomputable section

open IntermediateField TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

namespace SectionConjecture.Standard

variable {E L : Type} [Field E] [Field L] [Algebra E L]

private def layerUnitsEquiv (U : Subgroup Gal(L/E)) :
    Additive (fixedField U)ˣ ≃+ FixedPoints.addSubgroup U (Additive Lˣ) := by
  let M := fixedField U
  let f : Additive Mˣ →+ Additive Lˣ := (Units.map (algebraMap M L)).toAdditive
  have hfix (x : Additive Mˣ) : f x ∈ FixedPoints.addSubgroup U (Additive Lˣ) := by
    refine (FixedPoints.mem_addSubgroup U _ _).mpr fun g => ?_
    apply Additive.toMul.injective
    apply Units.ext
    exact (mem_fixedField_iff _ _).mp (x.toMul : M).2 g.val g.2
  let g := f.codRestrict (FixedPoints.addSubgroup U (Additive Lˣ)) hfix
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro a b h
    exact Additive.toMul.injective
      (Units.map_injective (algebraMap M L).injective
        (congrArg (fun x : FixedPoints.addSubgroup U (Additive Lˣ) => x.val.toMul) h))
  · intro x
    have hx : (x.val.toMul : L) ∈ M := by
      refine (mem_fixedField_iff _ _).mpr fun σ hσ => ?_
      exact congrArg (fun u : Additive Lˣ => (u.toMul : L))
        ((FixedPoints.mem_addSubgroup U _ _).mp x.2 ⟨σ, hσ⟩)
    have hM : (x.val.toMul : L) ∈ Set.range (algebraMap M L) := ⟨⟨_, hx⟩, rfl⟩
    obtain ⟨y, hy⟩ := (mem_range_iff_exists_units_map_eq (algebraMap M L) x.val.toMul).mp hM
    exact ⟨Additive.ofMul y, Subtype.ext (Additive.toMul.injective hy)⟩

private theorem layerUnitsEquiv_coe (U : Subgroup Gal(L/E)) (x : Additive (fixedField U)ˣ) :
    (((layerUnitsEquiv U x).val.toMul : Lˣ) : L) = algebraMap (fixedField U) L (x.toMul : fixedField U) :=
  rfl

variable [IsGalois E L] [TopologicalSpace (Additive Lˣ)] [DiscreteTopology (Additive Lˣ)]

private theorem subsingleton_H2_layer (U : OpenNormalSubgroup Gal(L/E))
    (h : Subsingleton (groupCohomology
      (Rep.ofMulDistribMulAction Gal((fixedField U.toSubgroup)/E) (fixedField U.toSubgroup)ˣ) 2)) :
    Subsingleton (H2 (Gal(L/E) ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (Additive Lˣ))) := by
  let M := fixedField U.toSubgroup
  let : TopologicalSpace Gal(M/E) := ⊥
  let : DiscreteTopology Gal(M/E) := ⟨rfl⟩
  let : TopologicalSpace (Additive Mˣ) := ⊥
  let : DiscreteTopology (Additive Mˣ) := ⟨rfl⟩
  let : ContinuousSMul Gal(M/E) (Additive Mˣ) := ⟨continuous_of_discreteTopology⟩
  let : DiscreteTopology (Gal(L/E) ⧸ U.toSubgroup) :=
    inferInstanceAs (DiscreteTopology (Gal(L/E) ⧸ U.toOpenSubgroup.toSubgroup))
  let C : ClosedSubgroup Gal(L/E) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let : C.Normal := inferInstanceAs U.toSubgroup.Normal
  let φ : (Gal(L/E) ⧸ U.toSubgroup) ≃ₜ* Gal(M/E) :=
    ⟨InfiniteGalois.normalAutEquivQuotient C,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let e := layerUnitsEquiv U.toSubgroup
  have he (σ : Gal(L/E) ⧸ U.toSubgroup) (u : Additive Mˣ) :
      e (φ σ • u) = σ • e u := by
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective σ
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    change (((e (φ (QuotientGroup.mk τ) • u)).val.toMul : Lˣ) : L) =
      τ (((e u).val.toMul : Lˣ) : L)
    rw [layerUnitsEquiv_coe, layerUnitsEquiv_coe]
    change algebraMap M L (InfiniteGalois.normalAutEquivQuotient C (QuotientGroup.mk τ)
      (u.toMul : M)) = τ (algebraMap M L (u.toMul : M))
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes τ M (u.toMul : M)
  let : Subsingleton (H2 Gal(M/E) (Additive Mˣ)) := by
    let : Subsingleton (groupCohomology (Rep.ofDistribMulAction ℤ Gal(M/E) (Additive Mˣ)) 2) := h
    exact (explicitH2IsoGroupCohomology Gal(M/E) (Additive Mˣ)).injective.subsingleton
  exact (explicitMap2Equiv Gal(M/E) (Additive Mˣ) (Gal(L/E) ⧸ U.toSubgroup)
    (FixedPoints.addSubgroup U.toSubgroup (Additive Lˣ)) φ e
    continuous_of_discreteTopology continuous_of_discreteTopology he).symm.injective.subsingleton

/-- If the finite Galois layers have vanishing degree-two unit cohomology,
so does the full Galois group with its discrete unit coefficients. -/
theorem subsingleton_units_cohomology_two_of_finite_layers
    (hs : ∀ U : OpenNormalSubgroup Gal(L/E), Subsingleton (groupCohomology
      (Rep.ofMulDistribMulAction Gal((fixedField U.toSubgroup)/E) (fixedField U.toSubgroup)ˣ) 2)) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ Gal(L/E) (Additive Lˣ))) := by
  let : ContinuousSMul Gal(L/E) (Additive Lˣ) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun u => stabilizer_isOpen_units (K := E) u.toMul
  let : T2Space Gal(L/E) := krullTopology_t2
  have compact (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] :
      LocallyCompactSpace G := inferInstance
  let : LocallyCompactSpace Gal(L/E) := compact _
  let : Subsingleton (H2 Gal(L/E) (Additive Lˣ)) := by
    refine ⟨fun x y => ?_⟩
    have hz (z : H2 Gal(L/E) (Additive Lˣ)) : z = 0 := by
      obtain ⟨U, c, rfl⟩ := exists_explicitInfl2_eq z
      let := subsingleton_H2_layer U (hs U)
      rw [Subsingleton.elim c 0, map_zero]
    exact (hz x).trans (hz y).symm
  exact (explicitH2AddEquivContinuousCohomology Gal(L/E) (Additive Lˣ)).symm.injective.subsingleton

end SectionConjecture.Standard
