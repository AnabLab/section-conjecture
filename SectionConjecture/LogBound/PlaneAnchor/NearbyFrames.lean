import SectionConjecture.LogBound.PlaneAnchor.StripInterior
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogExtension

/-!
# Regular frames at nearby points of the face

C2.13 of the plan on issue #2721: compare the regular factors and residues
of marked strips centred at nearby points, using one rational change of marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open Matrix Filter Topology

/-- Near any face point, the regular expansion chosen there and the
regular expansions chosen separately at nearby centres differ by
rational changes of marking, also on the central fibre. -/
theorem nearby_frames {X A : Type} [TopologicalSpace X] {H : Hall}
    {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    (T : ∀ x : X, MarkedStrip V (x, (0 : ℂ)) Prod.snd)
    (c : H.Pt → A) (inj : Function.Injective c) (eval : X × ℂ → A)
    (loc : ∀ x : X, ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ∀ z : ℂ, Puiseux.q z = p.2 →
      c (H.loc ((T x).mark p z)) = eval p)
    (change : ConstantChanges V) (compare : RegularOverlap n) (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ B : GL n ℚ,
      (T x).U (y, 0) = B.val.map (algebraMap ℚ ℂ) * (T y).U (y, 0) ∧
      B.val * (T y).N = (T x).N * B.val := by
  classical
  -- Keep the strip at x valid around each nearby centre.
  have hx : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), ∀ᶠ q in 𝓝 p,
      q ∈ (T x).domain ∧ ∀ z, Puiseux.q z = q.2 →
        c (H.loc ((T x).mark q z)) = eval q :=
    eventually_eventually_nhds.mpr (Filter.Eventually.and (T x).domain_mem (loc x))
  have face : Continuous (fun y : X ↦ (y, (0 : ℂ))) :=
    continuous_id.prodMk continuous_const
  filter_upwards [(face.tendsto x).eventually hx] with y hy
  have cx : ContinuousAt (T x).U (y, 0) := (interior_subset hy.self_of_nhds.1).1
  have good : ∀ᶠ p in 𝓝 (y, (0 : ℂ)),
      p ∈ (T x).domain ∧ p ∈ (T y).domain ∧
        ∀ z, Puiseux.q z = p.2 →
          H.loc ((T y).mark p z) = H.loc ((T x).mark p z) := by
    filter_upwards [hy, (T y).domain_mem, loc y] with p hp hpy hly
    exact ⟨hp.1, hpy, fun z hz ↦ inj ((hly z hz).trans (hp.2 z hz).symm)⟩
  have slice : Tendsto (fun w : ℂ ↦ (y, w)) (𝓝 0) (𝓝 (y, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (slice.eventually good)
  let L : Filter ℂ := comap Complex.im atTop
  have : NeBot L := (atTop_neBot : NeBot (atTop : Filter ℝ)).comap_of_range_mem
    (by rw [Complex.range_im]; exact Filter.univ_mem)
  have tq : Tendsto Puiseux.q L (𝓝 0) := by
    rw [Puiseux.q_eq]
    exact (Function.Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds
  -- Logarithms over a small punctured disk form a connected half-plane.
  let D := {z : ℂ | ‖Puiseux.q z‖ < r}
  have evD : ∀ᶠ z in L, z ∈ D := by
    simpa only [D, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using
      tq.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)
  have hd (z : ℂ) (hz : z ∈ D) :
      (y, Puiseux.q z) ∈ (T x).domain ∧ (y, Puiseux.q z) ∈ (T y).domain ∧
        ∀ t, Puiseux.q t = Puiseux.q z →
          H.loc ((T y).mark (y, Puiseux.q z) t) =
            H.loc ((T x).mark (y, Puiseux.q z) t) :=
    hball (by simpa only [D, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using hz)
  have conn : IsConnected D := (HodgeMetric.q_convex hr).isConnected evD.exists
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp conn
  have point : Continuous (fun z : D ↦ (y, Puiseux.q z)) :=
    continuous_const.prodMk (Puiseux.continuous_q.comp continuous_subtype_val)
  have pcx := (T x).continuous_period point continuous_subtype_val
    (fun z ↦ (hd z z.property).1) (fun _ ↦ rfl)
  have pcy := (T y).continuous_period point continuous_subtype_val
    (fun z ↦ (hd z z.property).2.1) (fun _ ↦ rfl)
  obtain ⟨B, hB⟩ := change
    (fun z : D ↦ (T y).mark (y, Puiseux.q z) z)
    (fun z : D ↦ (T x).mark (y, Puiseux.q z) z)
    (fun z ↦ (hd z z.property).2.2 z rfl) pcy pcx
  -- Use the same change on two consecutive sheets.
  have cmp (z : ℂ) (hz : z ∈ D) :
      B.val * (T y).N = (T x).N * B.val ∧
        B.val.map (algebraMap ℚ ℂ) * (T y).U (y, Puiseux.q z) =
          (T x).U (y, Puiseux.q z) := by
    have px := (interior_subset (hd z hz).1).2
    have py := (interior_subset (hd z hz).2.1).2
    apply compare (T y).N (T x).N B.val (T y).square (T x).square _ _ z
    · rw [← py z rfl]
      exact (V.P _).isUnit
    intro t ht
    have qt : Puiseux.q t = Puiseux.q z := by
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · rfl
      · rw [Set.mem_singleton_iff.mp ht, Puiseux.q_add_one]
    have htD : t ∈ D := by simpa only [D, Set.mem_ofPred_eq, qt] using hz
    have eqn := congrArg Units.val (V.P_eq _ _ ((hd t htD).2.2 t rfl))
    rw [hB ⟨t, htD⟩] at eqn
    change (V.P ((T x).mark (y, Puiseux.q t) t)).val =
      B.val.map (algebraMap ℚ ℂ) * (V.P ((T y).mark (y, Puiseux.q t) t)).val at eqn
    rw [qt, px t qt, py t qt] at eqn
    exact eqn.symm
  -- Continuity of the regular factors extends the comparison to time zero.
  obtain ⟨z, hz⟩ := evD.exists
  refine ⟨B, ?_, (cmp z hz).1⟩
  have tp : Tendsto (fun z : ℂ ↦ (y, Puiseux.q z)) L (𝓝 (y, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tq
  have tx := cx.tendsto.comp tp
  have ty := (T y).regular.self_of_nhds.tendsto.comp tp
  have tm : Tendsto (fun z : ℂ ↦ B.val.map (algebraMap ℚ ℂ) * (T y).U (y, Puiseux.q z))
      L (𝓝 (B.val.map (algebraMap ℚ ℂ) * (T y).U (y, 0))) :=
    (((continuous_const (y := B.val.map (algebraMap ℚ ℂ))).matrix_mul
      continuous_id).tendsto _).comp ty
  exact tendsto_nhds_unique_of_eventuallyEq tx tm (evD.mono fun z hz ↦ (cmp z hz).2.symm)

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
