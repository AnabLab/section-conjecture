import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Lefschetz.Move

/-!
# Moving points in a smooth family relative to one section

For trperiod, Lemma `lem:gen`, C2.16 of #2721. Near either branch at a
node, use smooth local coordinates on the corresponding component of
the normalization. Subtract the vector of the section before moving in
the base and add it back at the new base point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence.Betti

private theorem move_graph {B V : Type} [TopologicalSpace B] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] (v : B → V) (x : B × V)
    (h : ∀ᶠ b in 𝓝 x.1, ContinuousAt v b) :
    CanMove Prod.fst {y : B × V | y.2 = v y.1} x := by
  have left : Tendsto (fun p : (B × V) × B => p.1.1) (𝓝 (x, x.1)) (𝓝 x.1) :=
    continuous_fst.fst.continuousAt
  have right : Tendsto (fun p : (B × V) × B => p.2) (𝓝 (x, x.1)) (𝓝 x.1) :=
    continuous_snd.continuousAt
  refine CanMove.iff_exists.mpr ⟨fun p => (p.2, p.1.2 - v p.1.1 + v p.2), ?_⟩
  filter_upwards [left.eventually h, right.eventually h] with p h₁ h₂
  refine ⟨?_, rfl, ?_, ?_⟩
  · have c : ContinuousAt (fun q : (B × V) × B => v q.1.1) p :=
      h₁.comp (f := fun q : (B × V) × B => q.1.1) continuousAt_fst.fst
    exact continuousAt_snd.prodMk ((continuousAt_fst.snd.sub c).add h₂.snd'')
  · change p.1.2 - v p.1.1 + v p.2 = v p.2 ↔ p.1.2 = v p.1.1
    rw [add_eq_right, sub_eq_zero]
  · intro he
    refine Prod.ext he ?_
    change p.1.2 - v p.1.1 + v p.2 = p.1.2
    rw [he, sub_add_cancel]

private theorem move_chart {X B V : Type} [TopologicalSpace X] [TopologicalSpace B]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (f : X → B) (hf : Continuous f) (σ : B → X) (hc : Continuous σ)
    (hs : ∀ b, f (σ b) = b) (s : B) (e : OpenPartialHomeomorph X (B × V))
    (hx : σ s ∈ e.source) (he : ∀ x, (e x).1 = f x) :
    CanMove f (Set.range σ) (σ s) := by
  let v := fun b => (e (σ b)).2
  have h : ∀ᶠ b in 𝓝 (e (σ s)).1, ContinuousAt v b := by
    rw [he, hs]
    filter_upwards [(hc.tendsto s).eventually (e.open_source.eventually_mem hx)] with b hb
    exact ((e.continuousOn.continuousAt (e.open_source.mem_nhds hb)).comp hc.continuousAt).snd
  have hit : ∀ᶠ y in 𝓝 (σ s), σ (f y) ∈ e.source := by
    have lim : Tendsto (σ ∘ f) (𝓝 (σ s)) (𝓝 (σ s)) := by
      simpa only [Function.comp_apply, hs] using (hc.comp hf).tendsto (σ s)
    exact lim.eventually (e.open_source.eventually_mem hx)
  refine CanMove.of_chart e hx (move_graph v (e (σ s)) h) ?_
  filter_upwards [e.open_source.eventually_mem hx, hit] with y hy hσ
  refine ⟨he y, ?_⟩
  change (e y).2 = v (e y).1 ↔ y ∈ Set.range σ
  rw [he]
  constructor
  · intro eq
    have fst := (he (σ (f y))).trans ((hs (f y)).trans (he y).symm)
    exact ⟨f y, e.injOn hσ hy (Prod.ext fst eq.symm)⟩
  · rintro ⟨b, rfl⟩
    rw [hs]
    rfl

/-- Move points of a smooth family between nearby complex fibres. -/
theorem move_smooth {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] (x : X.pt ℂ) :
    CanMove f.pt ∅ x := by
  obtain ⟨e, hx, he⟩ := Scheme.Hom.SmoothAt.exists_ptChart (x := x) (f.smoothAt _)
  exact CanMove.of_prod_left e.toOpenPartialHomeomorph hx ∅
    (Eventually.of_forall fun y => ⟨he y, Iff.rfl⟩)

/-- A continuous section is preserved by local movement of the smooth
family at each point of that section. -/
theorem move_section {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f]
    (σ : S.pt ℂ → X.pt ℂ) (hc : Continuous σ) (hs : ∀ s, f.pt (σ s) = s) (s : S.pt ℂ) :
    CanMove f.pt (Set.range σ) (σ s) := by
  obtain ⟨e, hx, he⟩ := Scheme.Hom.SmoothAt.exists_ptChart (x := σ s) (f.smoothAt _)
  exact move_chart f.pt f.continuous_pt σ hc hs s e.toOpenPartialHomeomorph hx he

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff
