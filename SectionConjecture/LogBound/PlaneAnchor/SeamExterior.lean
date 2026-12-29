import SectionConjecture.LogBound.PlaneAnchor.PencilSeams
import SectionConjecture.LogBound.PlaneAnchor.SeamAtlas
import SectionConjecture.LogBound.PlaneAnchor.ProductAt
import SectionConjecture.LogBound.PlaneAnchor.SharedWindow

/-!
# The marked exterior over a neighbourhood of a time-zero parameter

Use the same window that carries the analytic readings at all nodes.
Over the central parameter the product is the identity. At every other
parameter its fixed labels have the two prescribed angular readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Smoothing.Exterior Set Topology

variable {S G E X ι : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    [Finite E] [Nonempty E] [TopologicalSpace X] [T2Space X]
    {F : Pencil S G} {A : E → Chart S G} {K : Set (S × G × ℂ)}
    {p : S} {g : G} {u v : E → ℂ} {π : X → S × G × ℂ}

/-- Turn the affine regularity and the node readings of a completed
pencil into the product used for the collar marking and the radial sweeps. -/
theorem SeamWindow.exterior (W : SeamWindow F A p g)
    (H : Cuts F A W.U K W.radius u v) (hK : K ∈ 𝓝 (p, g, (0 : ℂ)))
    (j : C(F.locus W.U, X)) (hj : IsOpenEmbedding j) (base : ∀ t, π (j t) = t.val.1)
    (hp : Continuous π) (hc : IsCompact (π ⁻¹' K))
    (P : PlaneCover π ι) (i : ι) (he : P.equation i = F.equation)
    (ha : ∀ z, j z ∈ (P.chart i).source ∧ (P.chart i (j z)).val = z.val)
    (reg : ∀ x ∈ H.exterior π j, π x = (p, g, 0) → P.Regular x) :
    let b := (p, g, (0 : ℂ))
    let D := H.exterior π j
    IsCompact D ∧ ∃ V : Set (S × G × ℂ), IsOpen V ∧ b ∈ V ∧
      ∃ R : H.Product π j V (fibreAt π D b),
        (∀ s o, s.val = b → R.map (s, o) = o.val) ∧ ∀ i z, (R.label i z).val = H.rim j i b z := by
  intro b D
  let := FiniteDimensional.trans ℝ ℂ S
  let := FiniteDimensional.trans ℝ ℂ G
  obtain ⟨compact, proper, seam, germs⟩ := H.pencil_seams hj base hp hc rfl hK
  have adapted (x : fibreAt π D b) : P.Adapted D (H.rim j) x.val := by
    rcases germs x.val x.property.1 x.property.2 with inside | ⟨k, hx, hn, hr⟩
    · exact P.interior (reg x.val x.property.1 x.property.2) inside
    · exact Cuts.at_rim hj.injective he ha W.directions hx hn hr
  obtain ⟨a, cover, proj, change, marked⟩ := P.seam_atlas Subtype.val adapted
  exact ⟨compact, Cuts.product_at hK proper seam a cover proj change marked⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
