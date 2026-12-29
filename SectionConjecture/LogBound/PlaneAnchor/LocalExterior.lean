import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.CompletedExterior

/-!
# A marked product on the projective pencil at every point of the face

Work in the base coordinates of the node readings. Only the compact
parameter neighbourhood may shrink. Both cuts and the working affine
charts are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open Filter Topology Set MvPolynomial Smoothing.Exterior Node

variable {S R E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CommRing R] {d : ℕ}
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}

variable [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S] [FiniteDimensional ℂ S]
    [Finite E] [Nonempty E] {z : E → S → ℂ × ℂ}
    {A : E → Node.Chart S (Terms d → ℂ)}
    {u v : E → ℂ} {K : Set (S × (Terms d → ℂ) × ℂ)}

/-- Use the same central representatives, marked windows, and two branch cuts
as the analytic readings on a sufficiently small compact neighbourhood. -/
theorem local_exterior (he : ∀ r, AnalyticAt ℂ (fun t => e t r) p)
    (nodes : NodalForm (e p ∘ a) (fun i => triple false (z i p)))
    (hd : 0 < d)
    (ha : ∀ i, (A i).At (analyticPencil e a b) p (z i) g)
    (W : Node.Chart.SeamWindow (analyticPencil e a b) A p g)
    (hK : K ∈ 𝓝 (p, g, (0 : ℂ)))
    (H : Node.Chart.Cuts (analyticPencil e a b) A W.U K W.radius u v) :
    let F := analyticPencil e a b
    let c := localForm e a b
    let π := fun x : total W.U c => x.val.1
    let t := (p, g, (0 : ℂ))
    ∃ (J : Set (S × (Terms d → ℂ) × ℂ)) (H' : Node.Chart.Cuts F A W.U J W.radius u v)
        (D : Completion F W.U c),
      J ⊆ K ∧ J ∈ 𝓝 t ∧
      let Z := H'.exterior π D.j
      IsCompact Z ∧ ∃ V : Set (S × (Terms d → ℂ) × ℂ), IsOpen V ∧ t ∈ V ∧
        ∃ P : H'.Product π D.j V (fibreAt π Z t),
          (∀ s o, s.val = t → P.map (s, o) = o.val) ∧
          ∀ i q, (P.label i q).val = H'.rim D.j i t q := by
  intro F c π t
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  have hol (m) : AnalyticAt ℂ (fun b => c b m) t := localForm_analytic he m
  have inside : ∀ᶠ y in 𝓝 t, y ∈ K := hK
  obtain ⟨J, hj, sub, compact⟩ :=
    local_compact_nhds (inside.and (eventually_all.mpr (fun m => (hol m).eventually_analyticAt)))
  have jk : J ⊆ K := fun _ h => (sub h).1
  have H' : Node.Chart.Cuts F A W.U J W.radius u v :=
    ⟨H.windows, compact, ⟨_, mem_of_mem_nhds hj⟩, jk.trans H.sub, H.left, H.right,
      H.below, H.above, fun i y hy => H.small i y (jk hy)⟩
  have h : c t = e p ∘ a := localForm_face
  obtain ⟨D⟩ := completion (F := F) (c := c) W.isOpen W.centre hd
    (by rw [show c (p,g,0) = _ from h]; exact nodes.monic.trans_ne one_ne_zero) localForm_chart
  exact ⟨J, H', D, jk, hj, D.product W H' hj ha
    (by rw [show c (p,g,0) = _ from h]; exact nodes) hol
    (fun m _ hy => ((sub hy).2 m).continuousAt.continuousWithinAt)⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
