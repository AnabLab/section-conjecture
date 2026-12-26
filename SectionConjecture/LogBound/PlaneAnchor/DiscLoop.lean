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

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
  {γ : I → ℂ × ℂ} (H : Chain F A w p q γ)
  {X : Type} [TopologicalSpace X] {i : X} {u : X → B}
  {g : X × I → ℂ × ℂ} {v : Fin (H.n+1) → B → ℂ × ℂ}

/-- The replacement of `Chain.replace` with its connectors given explicitly:
each one is the segment in the chart chosen at its own cut point. -/
theorem replace_link (hv : H.Vertices p v)
    (hu : Tendsto u (𝓝 i) (𝓝 p)) (hg : Continuous g) (h₀ : ∀ t, g (i,t) = γ t)
    (hf : ∀ᶠ s in 𝓝 i, ∀ t, F (u s,g (s,t)) = 0) :
    ∀ᶠ s in 𝓝 i, ∃ R : H.Replacement (u s) (fun t => g (s,t)) (fun j => v j (u s)),
      ∀ j t, (R.link j t).val =
        (H.pair (H.cut j)).left.segment (u s) (g (s,H.cut j)) (v j (u s)) t := by
  let M j := (H.pair (H.cut j)).left
  let D j := (H.pair (H.centre j)).left
  have cuts : ∀ᶠ s in 𝓝 i, ∀ j, u s ∈ (M j).window.U ∧
      g (s,H.cut j) ∈ (M j).window.domain ∧ v j (u s) ∈ (M j).window.domain := by
    refine eventually_all.mpr fun j => ?_
    have h : Continuous (fun s => g (s,H.cut j)) := hg.comp (continuous_id.prodMk continuous_const)
    exact (hu.eventually ((M j).window.base.mem_nhds (M j).window.initial)).and
      ((h.continuousAt.eventually ((M j).window.isOpen.eventually_mem
        (by dsimp only; rw [h₀]; exact (M j).window.mem))).and
      (((hv.analytic j).continuousAt.tendsto.comp hu).eventually
        ((M j).window.isOpen.eventually_mem (by rw [hv.initial]; exact (M j).window.mem))))
  have ends (j : Fin (H.n+1)) (l : Fin H.n)
      (h : γ (H.cut j) ∈ (D l).window.domain) :
      ∀ᶠ s in 𝓝 i, v j (u s) ∈ (D l).window.domain ∧
        ∀ t : I, (M j).segment (u s) (g (s,H.cut j)) (v j (u s)) t ∈ (D l).window.domain :=
    (((hv.analytic j).continuousAt.tendsto.comp hu).eventually
      ((D l).window.isOpen.eventually_mem (by rw [hv.initial]; exact h))).and
        (H.link_inside hv hu hg h₀ j (D l).window.isOpen h)
  filter_upwards [hf, hu.eventually hv.fibre, cuts, H.retains hg h₀, eventually_all.mpr
    (fun j => hu.eventually ((D j).window.base.mem_nhds (D j).window.initial)),
    eventually_all.mpr (fun j => ends j.castSucc j (H.left j).1),
    eventually_all.mpr (fun j => ends j.succ j (H.right j).1)] with s he hv' hcut hold hd hl hr
  let o : I → Fibre F (u s) := fun t => ⟨g (s,t), he t⟩
  let old : Path (o 0) (o 1) :=
    ⟨⟨o, (hg.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩, rfl, rfl⟩
  let b (j) : Fibre F (u s) := ⟨v j (u s), hv' j⟩
  let link (j) : Path (old (H.cut j)) (b j) :=
    (M j).window.chord (hcut j).1 (hcut j).2.1 (hcut j).2.2
  let chord (j : Fin H.n) : Path (b j.castSucc) (b j.succ) :=
    (D j).window.chord (hd j) (hl j).1 (hr j).1
  refine ⟨⟨o 0,o 1,old,b,fun _ => rfl,fun _ => rfl,link,chord,?_,fun _ _ => rfl,?_⟩,
    fun _ _ => rfl⟩
  · intro j hj t
    apply Subtype.ext
    change (M j).segment (u s) (g (s,H.cut j)) (v j (u s)) t = v j (u s)
    simpa only [Chart.segment, segmentCoord, hj, sub_self, mul_zero, add_zero] using
      (M j).window.unique _ (hcut j).1 _ (hcut j).2.2.1 (hv' j)
  · intro j
    have mem (x : Fibre F (u s)) := ((D j).window.mem_range (hd j) x).mpr
    refine disc_patch _ ((D j).window.embedding (hd j)) (fun t => mem _ ?_)
      (fun t => mem _ ?_) (fun t => mem _ ((hl j).2 t)) (fun t => mem _ ((hr j).2 t))
    · have e := Path.range_subpath_of_le old (H.cut j.castSucc) (H.cut j.succ)
        (H.mono (Fin.castSucc_le_succ j))
      obtain ⟨t',ht',eq⟩ := e.subset (Set.mem_range_self t)
      rw [← eq]
      exact (hold j t' ht').1
    · exact (D j).window.chord_mem (x := b j.castSucc) (y := b j.succ) (hd j) (hl j).1 (hr j).1 t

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
  filter_upwards [DiscLoop.replace_link H hv hu hg h₀ hf, closed,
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
