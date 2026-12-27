import SectionConjecture.LogBound.PlaneAnchor.PlaneCylinder
import Mathlib.Topology.Separation.Hausdorff

/-!
# The closed plane patch over a compact parameter set

In node coordinates the total patch is cut out by one continuous equation
in a compact product. Use the inverse chart to transport that compact set
to the original plane, retaining the parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Metric Set

variable {S G : Type}

/-- The closed model of the varying node, with independent radii. -/
def coordPatch (A : Chart S G) (K : Set (S × G × ℂ)) (u v : ℂ) :
    Set ((S × G × ℂ) × ℂ × ℂ) :=
  {q ∈ K ×ˢ (closedBall 0 ‖u‖ ×ˢ closedBall 0 ‖v‖) |
    q.2.1 * q.2.2 = q.1.2.2 * A.h q.1}

variable [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : Chart S G} {K : Set (S × G × ℂ)} {F : Pencil S G} {u v : ℂ} {r : ℝ}

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- Only continuity of the unit on the specified parameter set is needed. -/
theorem compact_coordPatch (hK : IsCompact K) (hh : ContinuousOn A.h K) (u v : ℂ) :
    IsCompact (A.coordPatch K u v) := by
  let D := K ×ˢ (closedBall (0 : ℂ) ‖u‖ ×ˢ closedBall (0 : ℂ) ‖v‖)
  have hc : IsCompact D :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hu : ContinuousOn (fun q : (S × G × ℂ) × ℂ × ℂ => A.h q.1) D :=
    hh.comp continuousOn_fst (fun _ h => h.1)
  have left : ContinuousOn (fun q : (S × G × ℂ) × ℂ × ℂ => q.2.1 * q.2.2) D := by
    fun_prop
  have right : ContinuousOn (fun q : (S × G × ℂ) × ℂ × ℂ => q.1.2.2 * A.h q.1) D :=
    (show ContinuousOn (fun q : (S × G × ℂ) × ℂ × ℂ => q.1.2.2) D by fun_prop).mul hu
  exact hc.of_isClosed_subset (hc.isClosed.isClosed_eq left right) (fun _ h => h.1)

/-- The image in the original plane is exactly the union of the closed
patches with their parameters. This equality does not need compactness. -/
theorem total_patch_image (W : ∀ y ∈ K, A.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    (fun q => (q.1, A.xy q)) '' A.coordPatch K u v =
      {q : (S × G × ℂ) × ℂ × ℂ | q.1 ∈ K ∧ q.2 ∈ A.patch F q.1 u v} := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨⟨y, z⟩, ⟨⟨hy, h₁, h₂⟩, he⟩, rfl⟩
    have hz : ‖z‖ ≤ r := max_le ((mem_closedBall_zero_iff.mp h₁).trans hu)
      ((mem_closedBall_zero_iff.mp h₂).trans hv)
    have hc := (W y hy).right z hz
    change y ∈ K ∧ A.xy (y, z) ∈ A.patch F y u v
    refine ⟨hy, ((W y hy).equation z hz).trans (sub_eq_zero.mpr he), ?_, ?_⟩
    · rw [hc]
    · rw [hc]
      exact ⟨mem_closedBall_zero_iff.mp h₁, mem_closedBall_zero_iff.mp h₂⟩
  · obtain ⟨y, x⟩ := q
    rintro ⟨hy, h₀, hx, h₁, h₂⟩
    have eq := (W y hy).equation (A.uv (y, x)) (max_le (h₁.trans hu) (h₂.trans hv))
    change F.equation (y, x) = 0 at h₀
    change A.xy (y, A.uv (y, x)) = x at hx
    rw [hx, h₀] at eq
    exact ⟨(y, A.uv (y, x)), ⟨⟨hy, mem_closedBall_zero_iff.mpr h₁,
      mem_closedBall_zero_iff.mpr h₂⟩, sub_eq_zero.mp eq.symm⟩, Prod.ext rfl hx⟩

/-- Compactness holds in the total space, across both kinds of fibre. -/
theorem compact_total_patch (hK : IsCompact K) (hh : ContinuousOn A.h K)
    (W : ∀ y ∈ K, A.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    IsCompact {q : (S × G × ℂ) × ℂ × ℂ | q.1 ∈ K ∧ q.2 ∈ A.patch F q.1 u v} := by
  rw [← total_patch_image W hu hv]
  have hc : ContinuousOn A.xy (A.coordPatch K u v) := by
    rintro ⟨y, z⟩ ⟨⟨hy, h₁, h₂⟩, _⟩
    have hz : ‖z‖ ≤ r := max_le ((mem_closedBall_zero_iff.mp h₁).trans hu)
      ((mem_closedBall_zero_iff.mp h₂).trans hv)
    exact ((W y hy).inverse z hz).continuousAt.continuousWithinAt
  exact (compact_coordPatch hK hh u v).image_of_continuousOn (continuousOn_fst.prodMk hc)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
