import SectionConjecture.LogBound.PlaneAnchor.PlaneCoordinates
import SectionConjecture.LogBound.PlaneAnchor.SeamDirection
import SectionConjecture.LogBound.PlaneAnchor.CutProduct

/-!
# The vertical coordinate of the exterior at a marked seam

A point on either seam lies in the distinguished affine chart. Use the
corresponding normalized axis for the implicit projection and keep its
value on a neighbourhood, so the restricted charts retain all labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Smoothing.Exterior Filter Topology Set

variable {S G E X ι : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {P : PlaneCover π ι} {i : ι}

/-- The coordinate read on a given side of the cut. -/
def axis (A : E → Chart S G) (j : C(F.locus U, X)) (u v : E → ℂ)
    (k : E × Bool) (x : X) : ℂ :=
  let w := (A k.1).coordinates j (u k.1) (v k.1) x
  bif k.2 then w.2 else w.1

/-- Use the same affine inclusion and the same equation for the node
chart and the ambient plane cover. -/
theorem at_rim (hj : Function.Injective j) (he : P.equation i = F.equation)
    (ha : ∀ z, j z ∈ (P.chart i).source ∧ (P.chart i (j z)).val = z.val)
    (hd : ∀ e y, y ∈ U → ∀ x ∈ (A e).patch F y (r : ℂ) (r : ℂ),
      (A e).Directions F (y, x) ∧ (A e).swap.Directions F (y, x))
    {x : X} {k : E × Bool} (hx : x ∈ (A k.1).region j r)
    (hn : ‖axis A j u v k x‖ = 1)
    (hr : ∀ᶠ y in 𝓝 x, y ∈ (A k.1).region j r ∧
      (y ∈ H.exterior π j ↔ 1 ≤ ‖axis A j u v k y‖) ∧
      ∀ l z, y = H.rim j l (π y) z ↔ l = k ∧ axis A j u v k y = phase k.2 z) :
    P.Adapted (H.exterior π j) (H.rim j) x := by
  let d := (A k.1).seamDirection (u k.1) (v k.1) k.2
  have read (y : X) (hy : y ∈ (A k.1).region j r) :
      d (P.chart i y).val = axis A j u v k y := by
    obtain ⟨z, _, rfl⟩ := hy
    rw [(ha z).2]
    exact seamDirection_apply hj _ _ _ _ z
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨i, (ha z).1, _, hr, d, ?_, .inr ⟨k, phase k.2, ?_, ?_⟩⟩
  · rw [(ha z).2, he]
    apply seam_direction (hd k.1) (H.left _) (H.right _) hz k.2
    rw [seamDirection_apply hj]
    exact hn
  · intro y hy
    dsimp only
    rw [read y hy.1]
    exact hy.2.1
  · intro y hy l w
    dsimp only
    rw [read y hy.1]
    exact hy.2.2 l w

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
