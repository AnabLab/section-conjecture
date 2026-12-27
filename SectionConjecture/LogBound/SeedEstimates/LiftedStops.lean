import SectionConjecture.LogBound.SeedEstimates.StepPatches

/-!
# Subdivide the generating routes with common vertex names

Trmark 163–186. The initial and final lifts are fixed. The lifted path
need not be injective, and two successive subdivision times may agree.
After interpolation the coordinates on each edge must be distinct.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open Filter Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {Z : Type} {x : P.Y} {s : Stem Z} {f : Z → ℂ}

/-- At this point we only need the separation on the edges of the path. -/
def Apart (s : Stem Z) (a b : ℂ) (g : Z → ℂ) : Prop :=
  ∀ k : Fin s.n, Stop.read g a b (s.stop k.castSucc) ≠ Stop.read g a b (s.stop k.succ)

/-- Lift nearby intermediate coordinates through the original nodes.
The last node is kept literally, including its sheet. -/
theorem lift_apart (r : s.Run f x)
    (steps : ∀ k : Fin s.n, ∀ᶠ v : P.Y × P.Y in 𝓝 (r.node k.castSucc, r.node k.succ),
      P.z v.1 ≠ P.z v.2 → Stride P.co v.1 v.2) :
    ∀ᶠ g in 𝓝 f, Apart s (P.z x) (P.aux (P.base x)) g →
      ∃ u : s.Run g x, u.Short ∧ u.target = r.target := by
  have node (i : Fin (s.n + 1)) : ∃ y : (Z → ℂ) → P.Y, Tendsto y (𝓝 f) (𝓝 (r.node i)) ∧
      (∀ᶠ g in 𝓝 f, P.co (y g) =
        (P.base x, Stop.read g (P.z x) (P.aux (P.base x)) (s.stop i))) ∧
      (i = 0 ∨ i = Fin.last _ → ∀ g, y g = r.node i) := by
    by_cases endpt : i = 0 ∨ i = Fin.last _
    · refine ⟨fun _ => r.node i, tendsto_const_nhds, .of_forall fun g => ?_, fun _ _ => rfl⟩
      rw [P.co_eq, r.over, r.coord]
      rcases endpt with rfl | rfl
      · rw [s.start]; rfl
      · rw [s.last]; rfl
    obtain ⟨e, he, co⟩ := P.local_co (r.node i)
    let h (g : Z → ℂ) := (P.base x, Stop.read g (P.z x) (P.aux (P.base x)) (s.stop i))
    have ht : Tendsto h (𝓝 f) (𝓝 (e (r.node i))) := by
      rw [← co, P.co_eq, r.over, r.coord]
      change ContinuousAt h f
      unfold h
      refine continuousAt_const.prodMk ?_
      cases s.stop i with
      | start | aux => exact continuousAt_const
      | mid z => exact (continuous_apply z).continuousAt
    refine ⟨e.symm ∘ h, ?_, ?_, fun contra => (endpt contra).elim⟩
    · have near := (e.symm.continuousAt (e.map_source he)).tendsto.comp ht
      rw [e.left_inv he] at near
      exact near
    · rw [co]
      filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source he))] with g hg
      exact e.right_inv hg
  choose y ht hy ends using node
  have short (k : Fin s.n) : ∀ᶠ g in 𝓝 f, P.z (y k.castSucc g) ≠ P.z (y k.succ g) →
      Stride P.co (y k.castSucc g) (y k.succ g) :=
    ((ht _).prodMk_nhds (ht _)).eventually (steps k)
  filter_upwards [eventually_all.mpr hy, eventually_all.mpr short] with g h step
  intro clear
  have reads (i) : P.z (y i g) = Stop.read g (P.z x) (P.aux (P.base x)) (s.stop i) :=
    congrArg Prod.snd (h i)
  refine ⟨⟨fun i => y i g, (ends _ (.inl rfl) g).trans r.source,
    fun i => (Prod.mk.inj (h i)).1, reads⟩, fun k => step k ?_, ends _ (.inr rfl) g⟩
  rw [reads, reads]
  exact clear k

variable {I : Type} {m : ℕ}

/-- Fresh internal names, one for each column and interior position. -/
abbrev Places (I : Type) (m : ℕ) := I × Fin (m + 1)

abbrev itinerary (m : ℕ) (i : I) : Stem (Places I m) where
  n := m + 2
  stop := Fin.cases .start (Fin.lastCases .aux fun k => .mid (i, k))
  start := by simp
  last := by rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

variable [Fintype I] [DecidableEq I] {B : Bell P I}

/-- The name at each tip and the original integral matrix are unchanged. -/
def routes (d : PathDesign B x) (m : ℕ) : ShearRoutes B (Places I m) where
  line := itinerary m
  name := d.name
  mat := d.mat
  det := d.det

def sample (d : PathDesign B x) (t : Fin (m + 2 + 1) → unitInterval) : Places I m → ℂ :=
  fun z => P.z (d.path z.1 (t z.2.castSucc.succ))

theorem sampled_run (d : PathDesign B x) (t : Fin (m + 2 + 1) → unitInterval)
    (first : t 0 = 0) (last : t (Fin.last _) = 1) (i : I) :
    ∃ r : (itinerary m i).Run (sample d t) x,
      (∀ j, r.node j = d.path i (t j)) ∧ r.target = d.tip i := by
  refine ⟨⟨fun j => d.path i (t j), ?_, fun _ => d.inside i _, ?_⟩,
    fun _ => rfl, ?_⟩
  · rw [first, Path.source]
  · intro j
    change Fin (m + 2 + 1) at j
    cases j using Fin.cases
    · rw [first, Path.source, (itinerary m i).start]; rfl
    · rename_i j
      cases j using Fin.lastCases
      · rw [Fin.succ_last, last, Path.target, (itinerary m i).last]
        change P.z (d.tip i) = P.aux (P.base x)
        have lands : P.z (d.tip i) = P.aux (P.base (d.tip i)) := d.lands i
        exact lands.trans (congrArg P.aux
          (show P.base (d.tip i) = _ by simpa using d.inside i 1))
      · simp [Stop.read, sample]
  · change d.path i (t (Fin.last _)) = d.tip i
    rw [last, Path.target]


variable {J : Type} {U : J → Type} [∀ j, TopologicalSpace (U j)]
    {L : ∀ j, MarkedLines (U j)} {C : ∀ j, Bell (L j) I} {y : ∀ j, (L j).Y}
    (a : ∀ j, PathDesign (C j) (y j))

/-- One open condition on the entire table precedes interpolation.
No disjointness is asked between nonadjacent visits. -/
theorem simultaneous [Finite J] :
    ∃ (m : ℕ) (t : Fin (m + 2 + 1) → unitInterval),
      t 0 = 0 ∧ t (Fin.last _) = 1 ∧ Monotone t ∧
      ∀ᶠ g in 𝓝 (fun j => sample (a j) t),
        ∀ j, (∀ i, Apart (itinerary m i) ((L j).z (y j)) ((L j).aux ((L j).base (y j))) (g j)) →
          (routes (a j) m).Sings (g j) (y j) := by
  obtain ⟨m, t, first, last, mono, step⟩ :=
    common_steps (E := fun q : J × I => (L q.1).Y) (F := fun q => U q.1)
      (fun q => (L q.1).co) (fun q => (a q.1).path q.2)
      (fun q => (L q.1).local_co) (fun q => ((a q.1).path q.2).continuous)
  refine ⟨m, t, first, last, mono, eventually_all.mpr fun j => ?_⟩
  have one (i : I) : ∀ᶠ g in 𝓝 (sample (a j) t),
      Apart (itinerary m i) ((L j).z (y j)) ((L j).aux ((L j).base (y j))) g →
      ∃ r : (itinerary m i).Run g (y j), r.Short ∧ r.target = (a j).tip i := by
    obtain ⟨r, nodes, tip⟩ := sampled_run (a j) t first last i
    rw [← tip]
    apply lift_apart r
    intro k
    rw [nodes, nodes]
    exact step (j, i) k
  have near := (continuous_apply j).tendsto (fun j => sample (a j) t)
  filter_upwards [near.eventually (eventually_all.mpr one)] with g h
  intro apart i
  obtain ⟨r, short, endpt⟩ := h i (apart i)
  refine ⟨r, short, ?_⟩
  change (C j).note ((a j).name i) r.target = (a j).mat.col i
  rw [endpt, (a j).sample]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
