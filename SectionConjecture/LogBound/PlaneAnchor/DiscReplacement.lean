import SectionConjecture.LogBound.PlaneAnchor.DiscReadings
import Mathlib.Topology.Subpath

/-!
# Replacing the transported path on a chain of discs

Use a single connector at each vertex in both incident discs. Each chord is
parametrized by the segment used for the analytic readings. At an endpoint
which is already a prescribed section the connector is constant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Set Filter Topology
open scoped unitInterval

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
  {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ} {γ : I → ℂ × ℂ}

/-- The affine coordinates of a segment taken in the chosen chart. -/
def Chart.segment (M : Chart F A w p z k) (s : B) (x y : ℂ × ℂ) (t : I) : ℂ × ℂ :=
  M.disc.xy (s, segmentCoord (k x) (k y) t)

namespace Chain

variable (H : Chain F A w p q γ)

/-- The affine fibre of this plane equation. -/
abbrev Fibre (F : B × ℂ × ℂ → ℂ) (s : B) := {x : ℂ × ℂ // F (s,x) = 0}

/-- A path in the affine fibre together with a chain of chords and the
comparisons in that fibre, keeping one connector at each vertex. -/
structure Replacement (s : B) (e : I → ℂ × ℂ) (v : Fin (H.n+1) → ℂ × ℂ) where
  source : Fibre F s
  target : Fibre F s
  old : Path source target
  vertex : Fin (H.n+1) → Fibre F s
  original : ∀ t, (old t).val = e t
  chosen : ∀ i, (vertex i).val = v i
  link : ∀ i, Path (old (H.cut i)) (vertex i)
  chord : ∀ i : Fin H.n, Path (vertex i.castSucc) (vertex i.succ)
  fixed : ∀ i, e (H.cut i) = v i → ∀ t, link i t = vertex i
  formula : ∀ i t, (chord i t).val =
    (H.pair (H.centre i)).left.segment s (v i.castSucc) (v i.succ) t
  patch : ∀ i : Fin H.n, Node.Patch (old.subpath (H.cut i.castSucc) (H.cut i.succ))
    (chord i) (link i.castSucc) (link i.succ)

variable {X : Type} [TopologicalSpace X] {i : X} {u : X → B}
  {g : X × I → ℂ × ℂ} {v : Fin (H.n+1) → B → ℂ × ℂ}

/-- A connector at a cut point stays in any disc containing the cut point,
regardless of which projection was used to draw the connector. -/
theorem link_inside (hv : H.Vertices p v)
    (hu : Tendsto u (𝓝 i) (𝓝 p)) (hg : Continuous g) (h₀ : ∀ t, g (i,t) = γ t)
    (j : Fin (H.n+1)) {V : Set (ℂ × ℂ)} (ho : IsOpen V) (hV : γ (H.cut j) ∈ V) :
    ∀ᶠ s in 𝓝 i, ∀ t : I, (H.pair (H.cut j)).left.segment (u s)
      (g (s,H.cut j)) (v j (u s)) t ∈ V := by
  let M := (H.pair (H.cut j)).left
  have hz : F (p,γ (H.cut j)) = 0 := by
    simpa only [M.vertex_at] using M.vertex_on.self_of_nhds
  have ha : Tendsto (fun s => g (s,H.cut j)) (𝓝 i) (𝓝 (γ (H.cut j))) := by
    rw [← h₀]
    exact (hg.tendsto _).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hb : Tendsto (fun s => v j (u s)) (𝓝 i) (𝓝 (γ (H.cut j))) := by
    rw [← hv.initial]
    exact (hv.analytic j).continuousAt.tendsto.comp hu
  exact (M.window.connector M.window.mem hz ho hV hu ha hb).mono fun _ h t => h _ t.property

/-- The transported path has a replacement whose connectors are explicit: each
one is the segment in the chart chosen at its own cut point. -/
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
      obtain ⟨t',ht',eq⟩ := e.subset (mem_range_self t)
      rw [← eq]
      exact (hold j t' ht').1
    · exact (D j).window.chord_mem (x := b j.castSucc) (y := b j.succ) (hd j) (hl j).1 (hr j).1 t

/-- Continuous motion of the reference arc suffices. The new vertices are
analytic, and only their agreement at the reference parameter is needed here. -/
theorem replace (hv : H.Vertices p v)
    (hu : Tendsto u (𝓝 i) (𝓝 p)) (hg : Continuous g) (h₀ : ∀ t, g (i,t) = γ t)
    (hf : ∀ᶠ s in 𝓝 i, ∀ t, F (u s,g (s,t)) = 0) :
    ∀ᶠ s in 𝓝 i, Nonempty (H.Replacement (u s) (fun t => g (s,t)) (fun j => v j (u s))) :=
  (H.replace_link hv hu hg h₀ hf).mono fun _ ⟨R,_⟩ => ⟨R⟩

open OAI.NumberTheory.Transcendence.Betti

variable {H} {s : B} {e : I → ℂ × ℂ} {b : Fin (H.n+1) → ℂ × ℂ}
  (R : H.Replacement s e b) {G : Type} [AddCommGroup G] {c : (cochain G (Fibre F s)).E 1}

/-- The intermediate connectors cancel. Only the two endpoint connectors
remain, with opposite signs, in the evaluation of the whole chain. -/
theorem Replacement.sum (hc : (cochain G (Fibre F s)).Cycle c) :
    ∑ j, pathEval (R.chord j) c =
      pathEval R.old c + pathEval (R.link (Fin.last H.n)) c - pathEval (R.link 0) c := by
  have : ContractibleSpace I := contractible_interval
  obtain ⟨V,hV⟩ := Node.ProbeTwist.exists_primitive hc R.old.toContinuousMap
  let v (j : Fin (H.n+1)) := V (H.cut j) + pathEval (R.link j) c
  have h (j : Fin H.n) : pathEval (R.chord j) c = v j.succ - v j.castSucc := by
    have he := hV (R.old.subpath (H.cut j.castSucc) (H.cut j.succ))
      ⟨Icc.convexComb (H.cut j.castSucc) (H.cut j.succ), by fun_prop⟩ (fun _ => rfl)
    simp only [ContinuousMap.coe_mk, Icc.convexComb_zero, Icc.convexComb_one] at he
    have eq := Node.ProbeTwist.patch_formula hc (R.patch j)
    rw [he] at eq
    rw [← add_right_inj (pathEval (R.link j.castSucc) c), ← eq]
    unfold v
    abel
  have hv : ∑ j : Fin H.n, (v j.succ - v j.castSucc) = v (Fin.last H.n) - v 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    have e := (Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
    exact (add_comm _ _).trans (e.trans (add_comm _ _))
  simp_rw [h]
  rw [hv, hV R.old (ContinuousMap.id I) (fun _ => rfl)]
  simp only [v, H.start, H.finish, ContinuousMap.id_apply]
  abel

/-- With the prescribed seam endpoints the path and its analytic replacement
give identical Betti readings over every additive coefficient group. -/
theorem Replacement.sum_fixed (hc : (cochain G (Fibre F s)).Cycle c)
    (h₀ : e 0 = b 0) (h₁ : e 1 = b (Fin.last H.n)) :
    ∑ j, pathEval (R.chord j) c = pathEval R.old c := by
  have zero (j) (h : e (H.cut j) = b j) : pathEval (R.link j) c = 0 := by
    rw [pathEval_congr (q := Path.refl (R.vertex j)) (R.fixed j h), pathEval_refl hc]
  rw [R.sum hc, zero 0 (by rwa [H.start]), zero (Fin.last H.n) (by rwa [H.finish]),
    add_zero, sub_zero]

end Chain

end SectionConjecture.LogBound.PlaneAnchor.Arc
