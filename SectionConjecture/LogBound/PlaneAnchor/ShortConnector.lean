import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Keeping a moving arc in a chart

A neighbourhood condition along a compact piece persists uniformly in its
parameter. In particular a short straight connector stays in a chart about
the common limit of its two endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Set Topology

variable {α β K Z : Type*} [TopologicalSpace α] [TopologicalSpace K] [TopologicalSpace Z]
    {i : α} {l : Filter β} {s : β → α}

/-- A compact family of limiting points permits a single eventual bound on the base. -/
theorem compact_piece_tendsto {T : Set K} (hT : IsCompact T)
    {F : β × K → Z} {F₀ : K → Z} {Q : α × Z → Prop} (hs : Tendsto s l (𝓝 i))
    (hF : ∀ t ∈ T, Tendsto F (l ×ˢ 𝓝 t) (𝓝 (F₀ t)))
    (hQ : ∀ t ∈ T, ∀ᶠ u in 𝓝 (i, F₀ t), Q u) :
    ∀ᶠ x in l, ∀ t ∈ T, Q (s x, F (x, t)) := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ T, Q (s z.1, F z) :=
    hT.mem_prod_nhdsSet_of_forall fun t ht =>
      ((hs.comp tendsto_fst).prodMk_nhds (hF t ht)).eventually (hQ t ht)
  exact h.curry.mono fun _ hx => hx.self_of_nhdsSet

/-- A moving compact piece, for instance a path on the unit interval. -/
theorem compact_piece [CompactSpace K] {F : α × K → Z} {Q : α × Z → Prop}
    (hF : Continuous F) (hQ : ∀ t, ∀ᶠ u in 𝓝 (i, F (i, t)), Q u) :
    ∀ᶠ x in 𝓝 i, ∀ t, Q (x, F (x, t)) := by
  have h := compact_piece_tendsto (F := F) (F₀ := fun t => F (i, t)) (Q := Q)
    isCompact_univ (show Tendsto id (𝓝 i) (𝓝 i) from tendsto_id)
    (fun t _ => by rw [← nhds_prod_eq]; exact hF.tendsto _) (fun t _ => hQ t)
  exact h.mono fun _ hx t => hx t (mem_univ t)

/-- Straight connectors with coalescing endpoints along any filter. -/
theorem short_connector_tendsto {a b : β → ℂ} {c : ℂ} {P : α × ℂ → Prop}
    (hs : Tendsto s l (𝓝 i)) (ha : Tendsto a l (𝓝 c)) (hb : Tendsto b l (𝓝 c))
    (hP : ∀ᶠ u in 𝓝 (i, c), P u) :
    ∀ᶠ x in l, ∀ t ∈ Icc (0 : ℝ) 1, P (s x, a x + (t : ℂ) * (b x - a x)) := by
  refine compact_piece_tendsto (F := fun z : β × ℝ => a z.1 + (z.2 : ℂ) * (b z.1 - a z.1))
    (F₀ := fun _ => c) isCompact_Icc hs ?_ (fun _ _ => hP)
  intro t _
  have ht : Tendsto (fun z : β × ℝ => (z.2 : ℂ)) (l ×ˢ 𝓝 t) (𝓝 (t : ℂ)) :=
    (Complex.continuous_ofReal.tendsto t).comp tendsto_snd
  simpa using (ha.comp tendsto_fst).add (ht.mul ((hb.sub ha).comp tendsto_fst))

/-- Every point of the connector stays near the common endpoint at the base point. -/
theorem short_connector {a b : α → ℂ} {c : ℂ} {P : α × ℂ → Prop}
    (ha : ContinuousAt a i) (hb : ContinuousAt b i) (ea : a i = c) (eb : b i = c)
    (hP : ∀ᶠ u in 𝓝 (i, c), P u) :
    ∀ᶠ x in 𝓝 i, ∀ t ∈ Icc (0 : ℝ) 1, P (x, a x + (t : ℂ) * (b x - a x)) :=
  short_connector_tendsto tendsto_id (ea ▸ ha.tendsto) (eb ▸ hb.tendsto) hP

end SectionConjecture.LogBound.PlaneAnchor.Arc
