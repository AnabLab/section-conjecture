import SectionConjecture.Foundations.RationalCupShift
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Third cohomology of finite-dimensional representations
-/

open CategoryTheory TauCeti Topology
open SectionConjecture.Foundations.ContinuousCoinduction

noncomputable section

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime]

/-- To prove a property of a finite-dimensional Hausdorff `ℚ_p`-representation, one
may equip its underlying space with the complete ultrametric norm of a choice of basis.
The topology and action remain definitionally unchanged. -/
theorem of_forall_ultrametric_topRep {G : Type} [Group G]
    (P : TopRep.{0} ℚ_[p] G → Prop)
    (h : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
      [IsUltrametricDist V] [CompleteSpace V] [FiniteDimensional ℚ_[p] V]
      (ρ : ContRepresentation ℚ_[p] G V), P (TopRep.of ρ))
    (M : TopRep.{0} ℚ_[p] G) [FiniteDimensional ℚ_[p] M.V] [T2Space M.V] :
    P M := by
  let ι := Fin (Module.finrank ℚ_[p] M.V)
  let e : M.V ≃L[ℚ_[p]] (ι → ℚ_[p]) := (Module.finBasis ℚ_[p] M.V).equivFunL
  let a := NormedAddCommGroup.induced M.V (ι → ℚ_[p]) e e.injective
  let : NormedAddCommGroup M.V :=
    { a with
      toMetricSpace := a.toMetricSpace.replaceTopology
        e.toHomeomorph.isEmbedding.toIsInducing.eq_induced }
  let : NormedSpace ℚ_[p] M.V := ⟨fun c x ↦ by
    change ‖e (c • x)‖ ≤ ‖c‖ * ‖e x‖
    rw [map_smul, norm_smul]⟩
  have : IsUltrametricDist M.V := ⟨fun x y z ↦
    IsUltrametricDist.dist_triangle_max (e x) (e y) (e z)⟩
  have : CompleteSpace M.V := FiniteDimensional.complete ℚ_[p] M.V
  exact h M.ρ

/-- The third cohomology of a finite-dimensional representation vanishes for a
profinite group of `p`-cohomological dimension at most two. -/
theorem subsingleton_continuousCohomology_three_of_cd
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] [TotallyDisconnectedSpace Q] (hcd : CohomologicalDimensionLE.{0} p Q 2)
    (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    (hW : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2) :
    Subsingleton (continuousCohomology 3 W) := by
  refine of_forall_ultrametric_topRep (p := p) (G := Q)
    (fun X ↦ Continuous (fun x : Q × X.V ↦ X.ρ x.1 x.2) →
      Subsingleton (continuousCohomology 3 X)) ?_ W hW
  intro V _ _ _ _ _ ρ hρ
  exact subsingleton_continuousCohomology_of_banach p hcd ρ hρ (by decide)

end SectionConjecture.Standard
