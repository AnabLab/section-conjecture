import SectionConjecture.AbelianVarieties.NeronTate
import OAI.AlgebraicGeometry.Stratification.Basic
import OAI.AlgebraicGeometry.Divisors.LineBundles.ReducedClosedFactor

/-! # Reduced closed subschemes and their points -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory SAV TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.AlgebraicGeometry.Divisors.LineBundles.ReducedClosedFactor.BundleCycles

namespace SectionConjecture.Phase2.AllHigh

open AV

private theorem range_reducedInclusion {X : Scheme} (Z : Closeds X) :
    Set.range (reducedClosedSubschemeι Z) = (Z : Set X) :=
  (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

/-- The reduced closed subscheme has the topology of its closed support. -/
theorem exists_reducedClosedHomeomorph {X : Scheme} (Z : Closeds X) :
    ∃ e : reducedClosedSubscheme Z ≃ₜ (Z : Set X),
      ∀ p, (e p).val = (reducedClosedSubschemeι Z) p := by
  refine ⟨(reducedClosedSubschemeι Z).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_reducedInclusion Z)), fun _ ↦ rfl⟩

/-- The reduced subscheme on an irreducible closed subset is integral. -/
theorem isIntegral_reducedClosedSubscheme {X : Scheme} {Z : Closeds X}
    (hz : IsIrreducible (Z : Set X)) : IsIntegral (reducedClosedSubscheme Z) := by
  obtain ⟨e, _⟩ := exists_reducedClosedHomeomorph Z
  have : IrreducibleSpace (Z : Set X) := Subtype.irreducibleSpace hz
  have : IrreducibleSpace (reducedClosedSubscheme Z) := e.irreducibleSpace_iff.mpr inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A morphism mapping one closed subset onto another induces a surjection on the
corresponding reduced closed subschemes. -/
theorem exists_reducedClosed_map {A : AbVar ℂ} (f : A.sch.left ⟶ A.sch.left)
    (Z W : Closeds A.sch.left) (h : f '' (Z : Set A.sch.left) = (W : Set A.sch.left)) :
    ∃ ψ : reducedClosedSubscheme Z ⟶ reducedClosedSubscheme W,
      ψ ≫ reducedClosedSubschemeι W = reducedClosedSubschemeι Z ≫ f ∧
        Function.Surjective ψ := by
  let g := reducedClosedSubschemeι Z ≫ f
  let j := reducedClosedSubschemeι W
  have : CompactSpace A.sch.left := QuasiCompact.compactSpace_of_compactSpace A.sch.hom
  have : IsNoetherian A.sch.left := { __ := LocallyOfFiniteType.isLocallyNoetherian A.sch.hom }
  have : NoetherianSpace (reducedClosedSubscheme Z) :=
    (reducedClosedSubschemeι Z).isClosedEmbedding.isEmbedding.isInducing.noetherianSpace
  have hgj : Set.range g ⊆ Set.range j := by
    change Set.range g ⊆ Set.range (reducedClosedSubschemeι W)
    rw [range_reducedInclusion, ← h]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (range_reducedInclusion Z).le (Set.mem_range_self p), rfl⟩
  let ψ := reducedClosedFactor j g hgj
  have hψ : ψ ≫ j = g := reducedClosedFactor_comp j g hgj
  refine ⟨ψ, hψ, fun w ↦ ?_⟩
  have hw : j w ∈ (W : Set A.sch.left) := (range_reducedInclusion W).le (Set.mem_range_self w)
  rw [← h] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  obtain ⟨p, rfl⟩ := (range_reducedInclusion Z).ge hz
  refine ⟨p, j.isClosedEmbedding.injective ?_⟩
  exact (congrArg (fun m : reducedClosedSubscheme Z ⟶ A.sch.left ↦ m p) hψ).trans hzw

/-- A complex rational point supported on a closed subset lifts to its reduced subscheme. -/
theorem exists_reducedClosed_point {A : AbVar ℂ} (Z : Closeds A.sch.left)
    (z : A.Point ℂ) (hz : image z ∈ (Z : Set A.sch.left)) :
    ∃ a : (reducedClosedSubscheme Z).pt ℂ, (reducedClosedSubschemeι Z).pt a = schemePt z := by
  let j := reducedClosedSubschemeι Z
  let g := (schemePt z).hom
  have hgj : Set.range g ⊆ Set.range j := by
    change Set.range g ⊆ Set.range (reducedClosedSubschemeι Z)
    rw [range_reducedInclusion]
    rintro _ ⟨p, rfl⟩
    change (Additive.toMul z).left p ∈ (Z : Set A.sch.left)
    rw [Subsingleton.elim (α := PrimeSpectrum ℂ) p default]
    exact hz
  exact ⟨⟨reducedClosedFactor j g hgj⟩, Scheme.pt.ext (reducedClosedFactor_comp j g hgj)⟩

end SectionConjecture.Phase2.AllHigh
