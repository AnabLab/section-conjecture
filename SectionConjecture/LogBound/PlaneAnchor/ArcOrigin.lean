import SectionConjecture.LogBound.PlaneAnchor.ArcEndpoints

/-!
# A common origin for the two continuations of a closed component loop

For trperiod, Lemma `lem:gen`, C2 of #2721. Using one projection at both
centres lets us continue the same ordinary point on the central face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ G] {F : Node.Pencil S G} {p : S} {g : G} {z : ℂ × ℂ}

/-- An ordinary point used to base a closed component cycle has a single
pair of analytic continuations for the beginning and end of the cycle. -/
theorem arc_origin (hz : F.central (p, z) = 0)
    (hn : fderiv ℂ (fun w => F.central (p, w)) z ≠ 0)
    (hf : AnalyticAt ℂ F.equation ((p, g, 0), z))
    (hf₀ : AnalyticAt ℂ F.equation ((p, 0, 0), z)) :
    ∃ a : Endpoint F p g, a.moving (p, g, 0) = z ∧ a.reference (p, 0, 0) = z := by
  let B : Empty → (S × G × ℂ) × ℂ × ℂ → ℂ := fun j => nomatch j
  have h := smoothAt_face (B := B) hz hn hf (fun j => nomatch j)
  have h₀ := smoothAt_face (B := B) hz hn hf₀ (fun j => nomatch j)
  obtain ⟨D⟩ := h.pair h₀ (fun y => y.2.2)
  have hu : Tendsto (fun t : S × G => (t.1, t.2, (0 : ℂ))) (𝓝 (p, g)) (𝓝 (p, g, 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  have hu₀ : Tendsto (fun t : S × G => (t.1, (0 : G), (0 : ℂ))) (𝓝 (p, g)) (𝓝 (p, 0, 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  refine ⟨⟨D.left.vertex, D.right.vertex, D.left.analytic_vertex, D.right.analytic_vertex,
    D.left.vertex_on, D.right.vertex_on, D.vertex_face hu hu₀ ?_⟩,
    D.left.vertex_at, D.right.vertex_at⟩
  exact Eventually.of_forall fun _ => by simp only [Node.Pencil.equation_face]

end SectionConjecture.LogBound.PlaneAnchor.Arc
