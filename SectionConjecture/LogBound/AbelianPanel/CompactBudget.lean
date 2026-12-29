import SectionConjecture.LogBound.AbelianPanel.Budget
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# Evaluating a compact family over a ring of functions of polynomial growth

Use affine neighbourhoods on the target and compact neighbourhoods on the
source. On each of the resulting pieces every regular reading in the chart
is bounded. The pieces need no semialgebraic description.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open Set Topology

namespace SectionConjecture.LogBound.AbelianPanel.Budget

variable {V : Type} [TopologicalSpace V] [LocallyCompactSpace V]
    {Y : Scheme.{0}} {w : V → Y.pt ℂ}

/-- A compact patch in an affine chart gives a point over every growth ring. -/
theorem chart_point (hw : Continuous w) (v : V) :
    ∃ U ∈ 𝓝 v, ∀ {X : Type} (g : Growth X) (u : X → V), (∀ x, u x ∈ U) →
      ∃ p : Y.pt (ring g), ∀ x, p.map (eval g x) = w (u x) := by
  obtain ⟨A, _, i, _, y, hy⟩ := (w v).exists_affine
  obtain ⟨U, hc, hn, ho⟩ := exists_compact_subset
    (i.isOpenEmbedding_pt.isOpen_range.preimage hw) (show w v ∈ range i.pt from ⟨y, hy⟩)
  have h (a : U) : ∃ z : (Sp A).pt ℂ, i.pt z = w a := ho a.property
  choose z hz using h
  have cz : Continuous z := i.isEmbedding_pt.continuous_iff.mpr (by
    rw [show i.pt ∘ z = w ∘ Subtype.val from funext hz]
    exact hw.comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp hc
  refine ⟨U, mem_interior_iff_mem_nhds.mp hn, ?_⟩
  intro X g u hu
  let f (x : X) := (z ⟨u x, hu x⟩).toRingHom
  have hf (a : A) : g.Bound (fun x => f x a) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((Sp.continuous_toRingHom_apply A a).comp cz).continuousOn
    exact Growth.bounded fun x => hC ⟨u x, hu x⟩ (mem_univ _)
  refine ⟨i.pt (Sp.pt (lift g f hf)), fun x => ?_⟩
  rw [← Scheme.pt.pt_map, Sp.pt_map, eval_lift]
  exact (congrArg i.pt (Sp.pt_toRingHom _)).trans (hz ⟨u x, hu x⟩)

variable {X : Type} (g : Growth X)

/-- Keep the original budget when passing to one piece of the family. -/
def restrict (D : Set X) : Growth D := ⟨fun x => g.base x, fun x => g.two x⟩

/-- To bound a function it suffices to work on arbitrary parts of the parameter
set where a given compact family has a lift to a point over the growth ring. -/
theorem bound_of_chart_points (hw : Continuous w) (u : X → V) {K : Set V}
    (hK : IsCompact K) (hu : ∀ x, u x ∈ K) {a : X → ℂ}
    (h : ∀ (D : Set X) (p : Y.pt (ring (restrict g D))),
      (∀ x : D, p.map (eval (restrict g D) x) = w (u x)) →
        (restrict g D).Bound (fun x => a x)) : g.Bound a := by
  choose U hn hp using chart_point hw
  have piece (v : V) : ∃ k : ℕ, ∀ x, u x ∈ U v → ‖a x‖ ≤ g.base x ^ k := by
    let D := u ⁻¹' U v
    obtain ⟨p, he⟩ := hp v (restrict g D) (fun x => u x) (fun x => x.property)
    obtain ⟨k, hk⟩ := h D p he
    exact ⟨k, fun x hx => hk ⟨x, hx⟩⟩
  choose k hk using piece
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover U (fun v _ => hn v)
  refine ⟨s.sup k, fun x => ?_⟩
  obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp (hs (hu x))
  exact (hk v x hx).trans (pow_le_pow_right₀ (g.one x) (Finset.le_sup hv))

end SectionConjecture.LogBound.AbelianPanel.Budget
