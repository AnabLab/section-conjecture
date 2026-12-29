import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder
import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist
import Mathlib.Analysis.Convex.Contractible

/-!
# Straightening a return inside a central node chart

For trperiod, Lemma `lem:gen`, C2 of #2721. The central patch is the
image of a pair of closed discs meeting at zero. The patch itself
is contractible, even though its parametrizing cylinder is not.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set Metric Topology
open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

private theorem cone_contractible (u v : ℂ) :
    ContractibleSpace (range (cone u v)) := by
  have star : StarConvex ℝ (0 : ℂ × ℂ) (range (cone u v)) := by
    rw [range_cone]
    rintro z ⟨hz, hu, hv⟩ a b ha hb hab
    have h (x : ℂ) : ‖b • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    rw [smul_zero, zero_add]
    refine ⟨?_, (h _).trans hu, (h _).trans hv⟩
    rcases mul_eq_zero.mp hz with e | e <;> simp [e]
  exact star.contractibleSpace (range_nonempty _)

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ} {u v : ℂ}
    {T : Type} [TopologicalSpace T] [T2Space T]

/-- The closed nodal patch is contractible in any separated realization
in which the affine points of the patch are distinct. -/
theorem Chart.Window.central_contractible (W : C.Window F y r) (hu : ‖u‖ ≤ r)
    (hv : ‖v‖ ≤ r) (hy : y.2.2 = 0) (j : C(F.fibre y, T))
    (hj : InjOn j (Subtype.val ⁻¹' C.patch F y u v)) :
    ContractibleSpace (j '' (Subtype.val ⁻¹' C.patch F y u v)) := by
  obtain ⟨m⟩ := W.central hu hv hy
  let D := range (cone u v)
  have bounded (z : ↥D) : z.val ∈ closedBall (0 : ℂ × ℂ) r := by
    have hz := z.property
    change z.val ∈ range (cone u v) at hz
    rw [range_cone] at hz
    exact mem_closedBall_zero_iff.mpr (max_le (hz.2.1.trans hu) (hz.2.2.trans hv))
  have mem (z : ↥D) : C.xy (y, z.val) ∈ C.patch F y u v := by
    obtain ⟨t, e⟩ := z.property
    rw [← e, ← m.apply t]
    exact m.mem t
  let f : ↥D → F.fibre y := fun z => ⟨C.xy (y, z.val), (mem z).1⟩
  have cf : Continuous f :=
    (W.continuousOn.comp_continuous continuous_subtype_val bounded).subtype_mk _
  have inj : Function.Injective (j ∘ f) := by
    intro z w e
    exact Subtype.ext (W.injOn (bounded z) (bounded w)
      (congrArg Subtype.val (hj (mem z) (mem w) e)))
  have eq : j '' (Subtype.val ⁻¹' C.patch F y u v) = range (j ∘ f) := by
    rw [← m.place_range j]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨cone u v t, t, rfl⟩, congrArg j (Subtype.ext (m.apply t).symm)⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, e⟩ := z.property
      refine ⟨t, congrArg j (Subtype.ext ?_)⟩
      change m.map t = C.xy (y, z.val)
      rw [m.apply, e]
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp (isCompact_range (cone u v).continuous)
  have emb := ((j.continuous.comp cf).isClosedEmbedding inj).isEmbedding
  rw [eq]
  exact emb.toHomeomorph.contractibleSpace_iff.mp (cone_contractible u v)

end SectionConjecture.LogBound.PlaneAnchor.Node
