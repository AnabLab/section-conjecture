import Mathlib.Basic.Complex.Basic
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Generic.SmoothMorphism
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic

/-! # Simultaneous generic smoothness for complex varieties -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Phase2.AllHigh

/-- A dominant map of integral complex varieties is smooth on a nonempty open where
both its source and its image points are smooth over `ℂ`. -/
theorem exists_open_smooth_dominant {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (πX : X ⟶ Spec (.of ℂ)) (πY : Y ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType πX] [LocallyOfFiniteType πY] (h : f ≫ πY = πX) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, f.SmoothAt x ∧ πX.SmoothAt x ∧ πY.SmoothAt (f x) := by
  have : LocallyOfFinitePresentation πX := inferInstance
  have : LocallyOfFinitePresentation (f ≫ πY) := h.symm ▸ this
  have : LocallyOfFinitePresentation f := locallyOfFinitePresentation_of_comp_ft f πY
  have hη : f (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec X).image f.continuous
  let U := (f.smoothLocus : Set X) ∩ (πX.smoothLocus : Set X) ∩ f ⁻¹' (πY.smoothLocus : Set Y)
  have ho : IsOpen U :=
    (f.smoothLocus.isOpen.inter πX.smoothLocus.isOpen).inter
      (πY.smoothLocus.isOpen.preimage f.continuous)
  have hs : genericPoint X ∈ f.smoothLocus :=
    OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Generic.SmoothMorphism.generic_mem
      f πY hη
  have hy : f (genericPoint X) ∈ πY.smoothLocus := by
    rw [hη]
    exact πY.genericPoint_mem_smoothLocus_of_perfectField
  refine ⟨U, ho, ⟨genericPoint X, ⟨⟨hs, πX.genericPoint_mem_smoothLocus_of_perfectField⟩, hy⟩⟩, ?_⟩
  rintro x ⟨⟨hf, hx⟩, hy⟩
  exact ⟨⟨f.fpAt x, Scheme.Hom.mem_smoothLocus.mp hf⟩,
    ⟨πX.fpAt x, Scheme.Hom.mem_smoothLocus.mp hx⟩,
    ⟨πY.fpAt (f x), Scheme.Hom.mem_smoothLocus.mp hy⟩⟩

end SectionConjecture.Phase2.AllHigh
