import SectionConjecture.LogBound.PlaneAnchor.DiscReplacement

/-!
# Closed loops with a moving base point

A continuous family of closed loops on nearby plane curves is replaced by
chords through analytic vertices, which need not include the base point of the
moving loop. The connecting paths at the two ends of the chain have the same
endpoints and lie in a single coordinate disc. They cancel in the reading of
every closed one-cochain, over every coefficient group (C2.6 of the plan on
issue #2721).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.Chain

open Filter Topology OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

namespace DiscLoop

/-- Two paths with the same endpoints inside one embedded disc give the same
reading of every closed singular one-cochain. -/
theorem pathEval_eq_of_disc {Y G : Type} [TopologicalSpace Y] [AddCommGroup G]
    {z : ℂ} {r : ℝ} {x y x' y' : Y} {a : Path x y} {b : Path x' y'}
    {c : (cochain G Y).E 1} (hc : (cochain G Y).Cycle c)
    (f : C(↥(Metric.ball z r), Y)) (hf : IsEmbedding f) (hx : x = x') (hy : y = y')
    (ha : ∀ t, a t ∈ Set.range f) (hb : ∀ t, b t ∈ Set.range f) :
    pathEval a c = pathEval b c := by
  subst hx hy
  have h := disc_square (a := Path.refl x) (b := Path.refl y) hc f hf ha hb
    (fun _ => by simpa using ha 0) (fun _ => by simpa using ha 1)
  simpa only [pathEval_refl hc, add_zero, zero_add] using h

end DiscLoop

/-- A continuous family of closed plane curves may have a moving base point.
The new analytic vertex can be different. The chord sum still reads the same
cycle for every choice of coefficients. -/
theorem replace_loop {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
    {γ : I → ℂ × ℂ} (H : Chain F A w p q γ)
    {X : Type} [TopologicalSpace X] {i : X} {u : X → B}
    {g : X × I → ℂ × ℂ} {v : Fin (H.n+1) → B → ℂ × ℂ}
    (hv : H.Vertices p v) (hu : Tendsto u (𝓝 i) (𝓝 p)) (hg : Continuous g)
    (h₀ : ∀ t, g (i,t) = γ t) (hf : ∀ᶠ s in 𝓝 i, ∀ t, F (u s,g (s,t)) = 0)
    (closed : ∀ᶠ s in 𝓝 i, g (s,0) = g (s,1) ∧ v 0 (u s) = v (Fin.last H.n) (u s)) :
    ∀ᶠ s in 𝓝 i, ∃ R : H.Replacement (u s) (fun t => g (s,t)) (fun j => v j (u s)),
      ∀ (L : Type) [AddCommGroup L] (c : (cochain L (Fibre F (u s))).E 1),
        (cochain L (Fibre F (u s))).Cycle c →
          ∑ j, pathEval (R.chord j) c = pathEval R.old c := by
  let W := (H.pair (H.cut 0)).left.window
  have h0 : γ (H.cut 0) ∈ W.domain := W.mem
  have h1 : γ (H.cut (Fin.last H.n)) ∈ W.domain := by
    have h := closed.self_of_nhds.1
    rw [h₀, h₀] at h
    rwa [H.finish, ← h, ← H.start]
  filter_upwards [H.replace_link hv hu hg h₀ hf, closed,
    hu.eventually (W.base.mem_nhds W.initial),
    H.link_inside hv hu hg h₀ 0 W.isOpen h0,
    H.link_inside hv hu hg h₀ (Fin.last H.n) W.isOpen h1] with s ⟨R,hR⟩ hs hU hl hr
  refine ⟨R, fun L _ c hc => ?_⟩
  have e : pathEval (R.link 0) c = pathEval (R.link (Fin.last H.n)) c := by
    refine DiscLoop.pathEval_eq_of_disc hc _ (W.embedding hU) ?_ ?_
      (fun t => (W.mem_range hU _).mpr ?_) (fun t => (W.mem_range hU _).mpr ?_)
    · apply Subtype.ext
      rw [R.original, R.original, H.start, H.finish]
      exact hs.1
    · apply Subtype.ext
      rw [R.chosen, R.chosen]
      exact hs.2
    · rw [hR]
      exact hl t
    · rw [hR]
      exact hr t
  rw [R.sum hc, e, add_sub_cancel_right]

end SectionConjecture.LogBound.PlaneAnchor.Arc.Chain
