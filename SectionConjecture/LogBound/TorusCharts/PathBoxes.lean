import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes
import Mathlib.Tactic.Linarith

/-!
# Open vertex boxes with one subdivision on every sheet

Trmark 163–186. At the fixed small nonzero cusp parameter, start
with the prescribed auxiliary paths and their flat patches. Subdivide
the parameter interval once for the entire finite family. At each
vertex intersect the open disks for the incident steps. This permits
independent perturbations while retaining the original subarcs in the
same patches as the steps, with room in both directions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open Metric Set Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

variable {X A : Type} {γ : X → A → unitInterval → ℂ} {U : X → A → Set (Set ℂ)}
  {ε : ℝ} {n : ℕ}

/-- A common clock. For each lift, path and step, keep a disk so
small that its tenfold enlargement lies inside a single flat patch. -/
structure PathBoxes (γ : X → A → unitInterval → ℂ) (U : X → A → Set (Set ℂ))
    (ε : ℝ) (n : ℕ) where
  t : Fin (n + 1) → unitInterval
  first : t 0 = 0
  last : t (Fin.last _) = 1
  mono : Monotone t
  z : X → A → Fin n → ℂ
  r : X → A → Fin n → ℝ
  positive : ∀ x a i, 0 < r x a i
  small : ∀ x a i, 2 * r x a i ≤ ε
  patch : ∀ x a i, ∃ V ∈ U x a, closedBall (z x a i) (10 * r x a i) ⊆ V
  arc : ∀ x a i, MapsTo (γ x a) (Icc (t i.castSucc) (t i.succ)) (ball (z x a i) (r x a i))

namespace PathBoxes

/-- Take one finite subdivision for all lifts and all path names.
Repeated times are allowed. The two spare steps ensure that no
edge joins two prescribed endpoints, even for a constant path. -/
theorem exists_boxes [Finite X] [Finite A] (hc : ∀ x a, Continuous (γ x a))
    (h : ∀ x a s, ∃ V ∈ U x a, IsOpen V ∧ γ x a s ∈ V) (he : 0 < ε) :
    ∃ m : ℕ, Nonempty (PathBoxes γ U ε (m + 2)) := by
  have tiny (s : unitInterval) (x : X) (a : A) :
      ∃ r : ℝ, 0 < r ∧ 2 * r ≤ ε ∧ ∃ V ∈ U x a, closedBall (γ x a s) (10 * r) ⊆ V := by
    obtain ⟨V, hv, ho, hm⟩ := h x a s
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp ho _ hm
    refine ⟨min (ε / 2) (d / 11), lt_min (by linarith) (by linarith), ?_, V, hv,
      (closedBall_subset_ball ?_).trans hsub⟩
    · linarith [min_le_left (ε / 2) (d / 11)]
    · linarith [min_le_right (ε / 2) (d / 11)]
  choose r pos size patch using tiny
  let W (s : unitInterval) := ⋂ x, ⋂ a, γ x a ⁻¹' ball (γ x a s) (r s x a)
  have op (s) : IsOpen (W s) := isOpen_iInter_of_finite fun x =>
    isOpen_iInter_of_finite fun a => isOpen_ball.preimage (hc x a)
  have cover : univ ⊆ ⋃ s, W s := fun s _ => mem_iUnion.mpr ⟨s,
    mem_iInter.mpr fun x => mem_iInter.mpr fun a => mem_ball_self (pos s x a)⟩
  obtain ⟨t, t0, mono, ⟨m, last⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op cover
  choose u hu using sub
  refine ⟨m, ⟨⟨fun j => t j, t0, last (m + 2) (Nat.le_add_right _ _), fun _ _ h => mono h,
    fun x a i => γ x a (u i), fun x a i => r (u i) x a, fun x a i => pos (u i) x a,
    fun x a i => size (u i) x a, fun x a i => patch (u i) x a, ?_⟩⟩⟩
  intro x a i s hs
  exact mem_iInter.mp (mem_iInter.mp (hu i hs) x) a

variable (b : PathBoxes γ U ε n) (x : X) (a : A)

/-- The same vertex is used on both incident steps. -/
def region (j : Fin (n + 1)) : Set ℂ :=
  ⋂ i : Fin n, if j = i.castSucc ∨ j = i.succ then ball (b.z x a i) (b.r x a i) else univ

theorem opens (j) : IsOpen (b.region x a j) := by
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_ball
  · exact isOpen_univ

theorem mem (j) : γ x a (b.t j) ∈ b.region x a j := by
  apply mem_iInter.mpr
  intro i
  have hi := b.mono (Fin.castSucc_lt_succ (i := i)).le
  split
  · next h =>
      apply b.arc
      rcases h with rfl | rfl
      · exact left_mem_Icc.mpr hi
      · exact right_mem_Icc.mpr hi
  · exact mem_univ _

variable {v : Fin (n + 1) → ℂ} (hv : ∀ j, v j ∈ b.region x a j)

include hv in
private theorem ends (i : Fin n) :
    v i.castSucc ∈ ball (b.z x a i) (b.r x a i) ∧ v i.succ ∈ ball (b.z x a i) (b.r x a i) := by
  constructor
  · simpa using mem_iInter.mp (hv i.castSucc) i
  · simpa using mem_iInter.mp (hv i.succ) i

include hv in
/-- The perturbed polygon still follows the specified path in the
sense of the itinerary construction. -/
theorem mesh : PathMesh (γ x a) ε v := by
  refine ⟨b.t, b.first, b.last, b.mono, ?_⟩
  intro i s hs
  obtain ⟨hl, hr⟩ := b.ends x a hv i
  have h := mem_ball.mp (b.arc x a i hs)
  have near (w) (hw : w ∈ ball (b.z x a i) (b.r x a i)) : dist w (γ x a s) < ε := by
    linarith [dist_triangle_right w (γ x a s) (b.z x a i), mem_ball.mp hw, b.small x a i]
  exact ⟨near _ hl, near _ hr⟩

/-- A disk at each end, including a positive margin beyond four
times the step. The old subarc stays in the very same flat patch. -/
def Fits (v : Fin (n + 1) → ℂ) (δ : ℝ) : Prop :=
  ∀ i : Fin n, ∃ V ∈ U x a,
    MapsTo (γ x a) (Icc (b.t i.castSucc) (b.t i.succ)) V ∧
    closedBall (v i.succ) (4 * dist (v i.castSucc) (v i.succ) + δ) ⊆ V ∧
    closedBall (v i.castSucc) (4 * dist (v i.succ) (v i.castSucc) + δ) ⊆ V

include hv in
theorem fits {δ : ℝ} (hd : ∀ i, δ ≤ b.r x a i) : b.Fits x a v δ := by
  intro i
  obtain ⟨V, hV, hsub⟩ := b.patch x a i
  obtain ⟨hl, hr⟩ := b.ends x a hv i
  have sub (p q) (hp : p ∈ ball (b.z x a i) (b.r x a i))
      (hq : q ∈ ball (b.z x a i) (b.r x a i)) :
      closedBall q (4 * dist p q + δ) ⊆ V := by
    intro y hy
    apply hsub
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hy, mem_ball.mp hp, mem_ball.mp hq, hd i,
      dist_triangle y q (b.z x a i), dist_triangle_right p q (b.z x a i)]
  refine ⟨V, hV, ?_, sub _ _ hl hr, sub _ _ hr hl⟩
  intro s hs
  exact hsub (mem_closedBall.mpr (by linarith [mem_ball.mp (b.arc x a i hs), b.positive x a i]))

/-- Choose the slack before choosing any of the points in the boxes. -/
theorem slack [Finite X] [Finite A] : ∃ δ : ℝ, 0 < δ ∧ ∀ x a v,
    (∀ j, v j ∈ b.region x a j) → b.Fits x a v δ := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x a i, δ ≤ b.r x a i :=
    eventually_all.mpr fun x => eventually_all.mpr fun a => eventually_all.mpr fun i =>
      ((eventually_lt_nhds (b.positive x a i)).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.le
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hr⟩ := (hpos.and h).exists
  exact ⟨δ, hδ, fun x a _ hv => b.fits x a hv (hr x a)⟩

/-- The short steps persist near the chosen parameter. The variations
of the vertices may be correlated, for example when paths share an
endpoint. The neighbourhood and slack work for every lift at once. -/
theorem stable [Finite X] [Finite A] {Y : Type} [TopologicalSpace Y] {y : Y}
    (p : Y → X → A → Fin (n + 1) → ℂ)
    (hc : ∀ x a j, ContinuousAt (fun w => p w x a j) y)
    (hp : ∀ x a j, p y x a j ∈ b.region x a j) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 y, ∀ x a, PathMesh (γ x a) ε (p w x a) ∧ b.Fits x a (p w x a) δ := by
  obtain ⟨δ, hδ, h⟩ := b.slack
  refine ⟨δ, hδ, eventually_all.mpr fun x => eventually_all.mpr fun a => ?_⟩
  have near : ∀ᶠ w in 𝓝 y, ∀ j, p w x a j ∈ b.region x a j :=
    eventually_all.mpr fun j => (hc x a j).eventually ((b.opens x a j).mem_nhds (hp x a j))
  exact near.mono fun w hw => ⟨b.mesh _ _ hw, h x a _ hw⟩

end PathBoxes
end
end SectionConjecture.LogBound.TorusCharts
