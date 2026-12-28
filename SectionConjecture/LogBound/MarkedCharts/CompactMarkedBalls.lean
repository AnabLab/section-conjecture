import SectionConjecture.LogBound.MarkedCharts.MarkedLocalInverse

/-!
# Uniform marked polydiscs over a compact window

The compact set of marks can be enlarged inside a prescribed open
before any short paths are selected. One radius then suffices for
all origins. Local uniqueness fixes the landing of each continuation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Filter Topology Metric

variable {h : ℕ} {H : Hall} {x : Fin h → H.A} {W V : Set H.Mark} {r R : ℝ} {y : H.Mark}

/-- A marked chart whose entire polydisc lies in the enlarged window. -/
def MarkedBall (x : Fin h → H.A) (V : Set H.Mark) (r : ℝ) (y : H.Mark) : Prop :=
  ∃ g : (Fin h → ℂ) → H.Mark, g (slotsAt x y) = y ∧
    ∀ z ∈ ball (slotsAt x y) r, g z ∈ V ∧ slotsAt x (g z) = z ∧ ContinuousAt g z ∧
      ∀ a, AnalyticAt ℂ (fun w => H.eval (g w) a) z

private theorem MarkedBall.mono (hb : MarkedBall x V r y) (sub : V ⊆ W) (le : R ≤ r) :
    MarkedBall x W R y := by
  obtain ⟨g, start, hg⟩ := hb
  refine ⟨g, start, fun z hz => ?_⟩
  have h := hg z (ball_subset_ball le hz)
  exact ⟨sub h.1, h.2⟩

private theorem MarkedInverse.nearby (inv : MarkedInverse x y) {U : Set H.Mark}
    (hy : U ∈ 𝓝 y) :
    ∃ (V : Set H.Mark) (r : ℝ), IsCompact V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ᶠ m in 𝓝 y, MarkedBall x V r m := by
  obtain ⟨g, good, left⟩ := inv
  have gu : ∀ᶠ z in 𝓝 (slotsAt x y), g z ∈ U :=
    good.self_of_nhds.2.1.eventually_mem (by rwa [left.self_of_nhds])
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (gu.and good)
  let V := closedBall (slotsAt x y) r
  have gc : ContinuousOn g V := fun z hz => (sub hz).2.2.1.continuousWithinAt
  refine ⟨g '' V, r / 2, (isCompact_closedBall ..).image_of_continuousOn gc,
    Set.image_subset_iff.mpr (fun z hz => (sub hz).1), half_pos hr, ?_⟩
  have near : ∀ᶠ m in 𝓝 y, slotsAt x m ∈ ball (slotsAt x y) (r / 2) :=
    (continuous_slotsAt x).continuousAt.eventually_mem (ball_mem_nhds _ (half_pos hr))
  filter_upwards [left, near] with m hm hn
  refine ⟨g, hm, fun z hz => ?_⟩
  have inside : z ∈ V := by
    apply mem_closedBall.mpr
    exact (dist_triangle z (slotsAt x m) (slotsAt x y)).trans
      ((add_le_add (mem_ball.mp hz).le (mem_ball.mp hn).le).trans (add_halves r).le)
  exact ⟨Set.mem_image_of_mem _ inside, (sub inside).2⟩

/-- Enlarge the window only within the chosen regular open. -/
theorem compact_marked_balls (hc : IsCompact W) {U : Set H.Mark} (ho : IsOpen U)
    (hu : W ⊆ U) (inv : ∀ m ∈ W, MarkedInverse x m) :
    ∃ (V : Set H.Mark) (r : ℝ), IsCompact V ∧ V ⊆ U ∧ 0 < r ∧
      ∀ m ∈ W, MarkedBall x V r m := by
  refine hc.induction_on (p := fun D => ∃ (V : Set H.Mark) (r : ℝ),
    IsCompact V ∧ V ⊆ U ∧ 0 < r ∧ ∀ m ∈ D, MarkedBall x V r m) ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, isCompact_empty, Set.empty_subset _, zero_lt_one, fun _ h => False.elim h⟩
  · rintro S T sub ⟨V, r, cv, vu, hr, h⟩
    exact ⟨V, r, cv, vu, hr, fun m hm => h m (sub hm)⟩
  · rintro S T ⟨V, r, cv, vu, hr, hs⟩ ⟨Z, s, cz, zu, hpos, ht⟩
    refine ⟨V ∪ Z, min r s, cv.union cz, Set.union_subset vu zu, lt_min hr hpos, ?_⟩
    rintro m (hm | hm)
    · exact (hs m hm).mono Set.subset_union_left (min_le_left ..)
    · exact (ht m hm).mono Set.subset_union_right (min_le_right ..)
  · intro y hy
    obtain ⟨V, r, cv, vu, hr, near⟩ := (inv y hy).nearby (ho.mem_nhds (hu hy))
    exact ⟨{m | MarkedBall x V r m}, mem_nhdsWithin_of_mem_nhds near,
      V, r, cv, vu, hr, fun _ hm => hm⟩

private theorem mark_hausdorff (H : Hall) : T2Space H.Mark := by
  refine ⟨fun a b ne => ?_⟩
  by_cases eq : H.loc a = H.loc b
  · exact H.covering.isSeparatedMap a b eq ne
  obtain ⟨U, V, hu, hv, ha, hb, disj⟩ := t2_separation eq
  exact ⟨_, _, hu.preimage H.loc.continuous, hv.preimage H.loc.continuous, ha, hb,
    disj.preimage H.loc⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]

/-- The actual marked path agrees with a proposed lift sharing its
slot readings and its starting mark. Only the actual path needs regularity. -/
theorem eq_of_slotsAt {m n : T → H.Mark} (cm : Continuous m) (cn : Continuous n)
    (inv : ∀ t, MarkedInverse x (m t)) (eq : ∀ t, slotsAt x (m t) = slotsAt x (n t))
    (a : T) (start : m a = n a) : m = n := by
  letI := mark_hausdorff H
  have op : IsOpen {t | m t = n t} := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    change m t = n t at ht
    obtain ⟨g, -, left⟩ := inv t
    have right : ∀ᶠ y in 𝓝 (n t), g (slotsAt x y) = y := by rwa [← ht]
    filter_upwards [cm.continuousAt.tendsto.eventually left,
      cn.continuousAt.tendsto.eventually right] with u hu hv
    exact hu.symm.trans ((congrArg g (eq u)).trans hv)
  have cl : IsClopen {t | m t = n t} := ⟨isClosed_eq cm cn, op⟩
  funext t
  change t ∈ {u | m u = n u}
  rw [cl.eq_univ ⟨a, start⟩]
  exact Set.mem_univ t

/-- The local section through the starting mark reads the entire path,
including the displaced endpoint on the original sheet. -/
theorem MarkedBall.follow {m : T → H.Mark} (cm : Continuous m) (a : T)
    (hb : MarkedBall x V r (m a)) (inv : ∀ t, MarkedInverse x (m t))
    (small : ∀ t, ‖slotsAt x (m t) - slotsAt x (m a)‖ < r) :
    ∃ g : (Fin h → ℂ) → H.Mark, (∀ t, g (slotsAt x (m t)) = m t) ∧
      ∀ z ∈ ball (slotsAt x (m a)) r, g z ∈ V ∧ ContinuousAt g z ∧
        ∀ b, AnalyticAt ℂ (fun w => H.eval (g w) b) z := by
  obtain ⟨g, start, hg⟩ := hb
  have inside (t) := hg (slotsAt x (m t)) (mem_ball.mpr (by rw [dist_eq_norm]; exact small t))
  have c : Continuous (fun t => g (slotsAt x (m t))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (inside t).2.2.1.comp (f := slotsAt x ∘ m) ((continuous_slotsAt x).comp cm).continuousAt
  have eq := eq_of_slotsAt cm c inv (fun t => (inside t).2.1.symm) a start.symm
  exact ⟨g, fun t => congrFun eq.symm t, fun z hz => ⟨(hg z hz).1, (hg z hz).2.2⟩⟩

end SectionConjecture.LogBound.MarkedCharts
