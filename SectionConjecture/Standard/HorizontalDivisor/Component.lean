import OAI.AlgebraicGeometry.NumericalDimension.PrimeSpecialization
import SectionConjecture.PartI.SpecialFibreGenus
import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.NormalModelComponents
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# Closed points on a single component of the special fibre

The closure of a component point of a normal model is an integral curve over the
residue field. The other components can be avoided when choosing a closed point.
This is the choice of a point in N1b.1, the first step of contraction.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Topology TopologicalSpace

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

private theorem component_curve [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (ζ : 𝒳.sch.left) (hζ : 𝒳.IsComponentPoint ζ) :
    ∃ (C : Scheme.{0}) (i : C ⟶ 𝒳.sch.left), IsClosedImmersion i ∧
      Set.range i = closure ({ζ} : Set 𝒳.sch.left) ∧
      topologicalKrullDim C = 1 ∧ JacobsonSpace C := by
  obtain ⟨F, _, _, η, hη⟩ := X.exists_genericPoint
  obtain ⟨v, hv, hζv⟩ := 𝒳.exists_isComponentValuation η hη ζ hζ
  let := FundamentalInequality.residueAlgebra hv
  obtain ⟨y, hy, hym, hξ⟩ := 𝒳.exists_hom_fibre η hv hζv
  let B := 𝒳.fibre (algebraMap O (ResidueField O))
  let C := y.image
  let a : B.X ⟶ 𝒳.sch.left :=
    pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (residue O)))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (residue O))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst 𝒳.sch.hom
    (Spec.map (CommRingCat.ofHom (residue O)))))
  have : QuasiCompact y := quasiCompact_of_noetherianSpace_source _
  have : IsIntegral C := OAI.NumericalDimensionOne.integral_image y
  let π : C ⟶ Spec (.of (ResidueField O)) := y.imageι ≫ B.π
  let : C.Over (Spec (.of (ResidueField O))) := ⟨π⟩
  have : LocallyOfFiniteType π := by
    change LocallyOfFiniteType (y.imageι ≫ B.π)
    infer_instance
  have : LocallyOfFiniteType (C ↘ Spec (.of (ResidueField O))) := ‹LocallyOfFiniteType π›
  have hg : IsGenericPoint (y.toImage (closedPoint (ResidueField v))) (Set.univ : Set C) := by
    have hr : Set.range y.toImage = {y.toImage (closedPoint (ResidueField v))} :=
      Set.range_eq_singleton fun q => congrArg y.toImage (Subsingleton.elim _ _)
    change closure {y.toImage (closedPoint (ResidueField v))} = Set.univ
    rw [← hr, y.toImage.denseRange.closure_range]
  have : Flat y.toImage := SpecialFibreStalk.flat_of_eq_genericPoint _ (hg.eq (genericPoint_spec C))
  have : Mono y.toImage := mono_of_mono_fac y.toImage_imageι
  have heq : y.toImage ≫ (C ↘ Spec (.of (ResidueField O))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField v))) := by
    change y.toImage ≫ y.imageι ≫ B.π = _
    rw [← Category.assoc, y.toImage_imageι]
    exact hy
  obtain ⟨e⟩ := JacobianGenus.exists_genericEquiv y.toImage heq
  have hd : topologicalKrullDim C = 1 := by
    apply (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff (ResidueField O)).mp
    apply TauCeti.isFunctionField_iff_trdeg_eq_one.mpr
    exact e.trdeg_eq.symm.trans (𝒳.isFunctionField_residueField η hη hv hζv).trdeg_eq_one
  refine ⟨C, y.imageι ≫ a, inferInstance, ?_, hd, LocallyOfFiniteType.jacobsonSpace π⟩
  have hr : Set.range y.imageι = closure (Set.range y) := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  have hry : Set.range y = {y (closedPoint (ResidueField v))} :=
    Set.range_eq_singleton fun p => congrArg y (Subsingleton.elim _ _)
  change Set.range (a ∘ y.imageι) = _
  rw [Set.range_comp, hr, hry, ← a.isClosedEmbedding.closure_image_eq, Set.image_singleton]
  exact congrArg (fun z => closure {z}) hξ

private theorem dim_one_isClosed_singleton {C : Scheme.{0}}
    (hd : topologicalKrullDim C = 1) {x z : C} (h : z ⤳ x) (hne : x ≠ z) :
    IsClosed ({x} : Set C) := by
  let _ := specializationOrder C
  have hle (w : C) : Order.coheight w ≤ 1 := by
    have := (TauCeti.coheight_le_topologicalKrullDim w).trans hd.le
    exact_mod_cast this
  have hlt : x < z := lt_of_le_of_ne h hne
  have hp : 0 < Order.coheight x :=
    Order.coheight_pos.mpr fun hm => hlt.not_ge (hm hlt.le)
  exact TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hle
    (le_antisymm (hle x) (Order.one_le_iff_ne_zero.mpr hp.ne'))

/-- Every proper specialization of the generic point of a component of the special fibre
is a closed point of the model (N1b.1, Liu §8.3). -/
theorem NormalModel.isClosed_singleton_of_component_specialization [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) {ζ y : 𝒳.sch.left} (hζ : 𝒳.IsComponentPoint ζ)
    (hζy : ζ ⤳ y) (hy : y ≠ ζ) : IsClosed ({y} : Set 𝒳.sch.left) := by
  obtain ⟨C, i, hi, hr, hd, _⟩ := component_curve 𝒳 ζ hζ
  obtain ⟨z, rfl⟩ : ζ ∈ Set.range i := hr ▸ subset_closure (Set.mem_singleton ζ)
  obtain ⟨w, rfl⟩ : y ∈ Set.range i := hr ▸ hζy.mem_closure
  have hs : z ⤳ w := i.isClosedEmbedding.isInducing.specializes_iff.mp hζy
  have hw := dim_one_isClosed_singleton hd hs (fun hz => hy (congrArg i hz))
  simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap _ hw

/-- A component of the special fibre has a closed point away from the other components.
It is a proper specialization of the generic point (N1b.1, Liu §8.3). -/
theorem NormalModel.exists_component_specialization [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (ζ : 𝒳.sch.left) (hζ : 𝒳.IsComponentPoint ζ) :
    ∃ x : 𝒳.sch.left, 𝒳.sch.hom.base x = closedPoint O ∧
      IsClosed ({x} : Set 𝒳.sch.left) ∧ ζ ⤳ x ∧ x ≠ ζ ∧
      ∀ ζ', 𝒳.IsComponentPoint ζ' → ζ' ⤳ x → ζ' = ζ := by
  obtain ⟨C, i, hi, hr, hd, hj⟩ := component_curve 𝒳 ζ hζ
  have hnonclosed : ¬ IsClosed ({ζ} : Set 𝒳.sch.left) := by
    intro hc
    have he := hr.trans hc.closure_eq
    have : Subsingleton C := ⟨fun p q => i.isClosedEmbedding.injective
      ((Set.mem_singleton_iff.mp (he ▸ Set.mem_range_self p)).trans
        (Set.mem_singleton_iff.mp (he ▸ Set.mem_range_self q)).symm)⟩
    have h := topologicalKrullDim_zero_of_discreteTopology C
    rw [hd] at h
    norm_num at h
  let S : Set 𝒳.sch.left := {a | 𝒳.IsComponentPoint a ∧ a ≠ ζ}
  have hS : S.Finite := 𝒳.finite_setOf_isComponentPoint.subset fun _ ha => ha.1
  let Z : Set 𝒳.sch.left := ⋃ t ∈ S, closure {t}
  have hZ : IsClosed Z := hS.isClosed_biUnion fun _ _ => isClosed_closure
  have hζZ : ζ ∉ Z := by
    intro h
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp h
    exact ha.2 (hζ.2 a ha.1.1 (specializes_iff_mem_closure.mpr hz))
  obtain ⟨z, hz⟩ : ζ ∈ Set.range i := hr ▸ subset_closure (Set.mem_singleton ζ)
  have hopen : IsOpen (i ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage i.continuous
  have hzU : z ∈ i ⁻¹' Zᶜ := by
    change i z ∉ Z
    rwa [hz]
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints ⟨z, hzU⟩ hopen.isLocallyClosed
  have hxcl : IsClosed ({i x} : Set 𝒳.sch.left) := by
    simpa only [Set.image_singleton] using i.isClosedEmbedding.isClosedMap _ hxc
  have hxsp : ζ ⤳ i x := specializes_iff_mem_closure.mpr (hr ▸ Set.mem_range_self x)
  refine ⟨i x, ?_, hxcl, hxsp, fun heq => hnonclosed (heq ▸ hxcl), ?_⟩
  · have hs := hxsp.map 𝒳.sch.hom.continuous
    rw [hζ.1] at hs
    exact hs.mem_closed (isClosed_singleton_closedPoint O) rfl
  · intro ζ' hζ' hz'
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨ζ', ⟨hζ', hn⟩, hz'.mem_closure⟩)

end SectionConjecture.SmoothProjCurve
