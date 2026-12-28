import SectionConjecture.LogBound.PlaneAnchor.FibreTwist
import SectionConjecture.LogBound.PlaneAnchor.AccessEnd

/-!
# Choosing the same small fibre for the square and the turn
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology Metric Smoothing OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {d : ℕ} [NeZero d]

/-- The chart, exterior path and motion precede the choice of the access radius. -/
theorem TracedSquare.small_fibre (Q : TracedSquare d) (hd : 3 ≤ d)
    (ha : rot d ^ d = -1) :
    ∀ᶠ b : ℝ in 𝓝[>] 0,
      ∀ {Y : Type} [TopologicalSpace Y] (j : C(Y, Pencil d (rot d))),
      Topology.IsEmbedding j → (∀ x, time (j x) = ((b ^ 2 : ℝ) : ℂ)) →
      (∀ y, time y = ((b ^ 2 : ℝ) : ℂ) → y ∈ Set.range j) →
      ∀ {x : Y} (p : Path x x), (∀ t, j (p t) = inPencil hd (rot d) (Q.xy 1 b t)) →
      ∃ (F : C(I × Y, Pencil d (rot d))) (T : C(Y, Y)),
        (∀ t y, time (F (t,y)) = around (b ^ 2) t) ∧
        (∀ y, F (0,y) = j y) ∧ (∀ y, F (1,y) = j (T y)) ∧
        ∀ {A : Type} [AddCommGroup A] (w : cohom A Y 1),
          (pull A T).H 1 w = w ↔ loopValue p w = 0 := by
  have ct : Continuous (Q.R 1) :=
    Q.cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨(zero_le_one : (0 : ℝ) ≤ 1), trivial⟩
  obtain ⟨u, hu, hz, hs, hsign, hp⟩ := neck_and_return hd ha (Q.R 1) ct Q.inj Q.origin
    (fun t => by simpa using Q.eqn 1 t zero_le_one)
  let e := productChart hd (rot d) u
  have he : (0 : ℂ × ℂ) ∈ e.target := by
    let z := inPencil hd (rot d) (rot d, rot d)
    obtain ⟨hm, he⟩ := vertex_zero hd u hu hz (x := z) rfl
    exact he ▸ e.map_source hm
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds he)
  obtain ⟨r, ⟨P⟩, hr, hr'⟩ := (hp.and
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)))).exists
  change r < δ at hr'
  have hc : closedBall 0 r ⊆ e.target := (closedBall_subset_closedBall hr'.le).trans hsub
  obtain ⟨H⟩ := pencil_outside hd ha u hu hz hs hr hc
  have hlim : Tendsto (fun b : ℝ => b ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hp : ContinuousAt (fun b : ℝ => b ^ 2) 0 := by fun_prop
    simpa using (hp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Q.end_chart hd u hsign, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr),
    hlim.eventually (gt_mem_nhds H.pos),
    hlim.eventually (gt_mem_nhds (show 0 < r ^ 2 / 16 by positivity))] with b hq hb hbr heps hsmall
  change 0 < b at hb
  change b < r at hbr
  change b ^ 2 < r ^ 2 / 16 at hsmall
  intro Y top j hj time_eq full x p heq
  have hf : InFibre e r (b ^ 2) j :=
    ⟨hr, sq_pos_of_pos hb, pow_lt_pow_left₀ hbr hb.le (by decide), hc, fun _ hx => productChart_time hd u hs hx,
      hj, time_eq, full⟩
  have hmem (t : I) : j (p t) ∈ filled e r := by
    rw [heq, mem_filled _ hc]
    exact ⟨(hq t).1, (hq t).2.1.trans_le hbr.le⟩
  have hstart : (e (j x)).1 = (b : ℂ) := by
    have h₀ : (e (j (p 0))).1 =
        (b : ℂ) * (Circle.exp (2 * Real.pi * Q.α 0) : ℂ) := by rw [heq]; exact (hq 0).2.2
    simpa [Q.start] using h₀
  refine fibre_twist hd u P H hsmall heps j hf p hmem Q.α Q.start Q.finish ?_
  intro t
  change (e (j (p t))).1 = (e (j x)).1 * _
  rw [hstart, heq]
  exact (hq t).2.2

end SectionConjecture.LogBound.PlaneAnchor.Fermat
