import SectionConjecture.LogBound.PlaneAnchor.PlaneCylinder
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Choose

/-!
# Simultaneous windows for the plane cylinders

Separate the finitely many labelled centres before choosing the cuts. All
smaller closed patches stay separated throughout the same neighbourhood
of the central parameter, including the central fibre itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology Set

variable {S G : Type} {F : Pencil S G} {C : Chart S G} {y : S × G × ℂ} {r : ℝ}

/-- The chart inverse places every cut patch in the prescribed region. -/
theorem patch_subset {V : Set (ℂ × ℂ)}
    (inside : ∀ z : ℂ × ℂ, ‖z‖ ≤ r → C.xy (y, z) ∈ V)
    {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    C.patch F y u v ⊆ V := by
  rintro x ⟨_, hx, h₁, h₂⟩
  have h := inside (C.uv (y, x)) (max_le (h₁.trans hu) (h₂.trans hv))
  rwa [hx] at h

variable [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The inverse and equation on a closed box restrict to any smaller box. -/
theorem Window.shrink {t : ℝ} (h : C.Window F y r) (ht : t ≤ r) :
    C.Window F y t :=
  ⟨fun z hz => h.inverse z (hz.trans ht), fun z hz => h.right z (hz.trans ht),
    fun z hz => h.equation z (hz.trans ht)⟩

variable {E : Type} [Finite E] {A : E → Chart S G} {a : E → S → ℂ × ℂ}
    {p : S} {g : G} {V : E → Set (ℂ × ℂ)}

/-- Take one radius and one parameter neighbourhood for the entire family. -/
theorem common_windows (h : ∀ e, (A e).At F p (a e) g)
    (ho : ∀ e, IsOpen (V e)) (ha : ∀ e, a e p ∈ V e) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ e,
      (A e).Window F y r ∧ ∀ z : ℂ × ℂ, ‖z‖ ≤ r → (A e).xy (y, z) ∈ V e := by
  choose ρ hρ w using fun e => (h e).window (ho e) (ha e)
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, t < ρ e :=
    eventually_all.mpr fun e => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hρ e))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨r, hr, bound⟩ := (pos.and small).exists
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_all.mpr w] with y hy e
  exact ⟨(hy e).1.shrink (bound e).le, fun z hz => (hy e).2 z (hz.trans (bound e).le)⟩

/-- The disjointness inputs for both fibres of `Necks.placed_inputs`.
The regions V can be chosen to avoid previously selected component loops.
Neither the cuts nor the smoothing parameter enter the choice of radius. -/
theorem disjoint_windows (h : ∀ e, (A e).At F p (a e) g)
    (hi : Function.Injective fun e => a e p)
    (ho : ∀ e, IsOpen (V e)) (ha : ∀ e, a e p ∈ V e) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)),
      (∀ e, (A e).Window F y r) ∧
      (∀ e (z : ℂ × ℂ), ‖z‖ ≤ r → (A e).xy (y, z) ∈ V e) ∧
      ∀ u v : E → ℂ, (∀ e, ‖u e‖ ≤ r) → (∀ e, ‖v e‖ ≤ r) →
        (∀ e, (A e).patch F y (u e) (v e) ⊆ V e) ∧
        ∀ i k, i ≠ k →
          Disjoint ((A i).patch F y (u i) (v i)) ((A k).patch F y (u k) (v k)) := by
  obtain ⟨U, hU, sep⟩ := (Set.finite_range (fun e => a e p)).t2_separation
  let W := fun e => U (a e p) ∩ V e
  have op : ∀ e, IsOpen (W e) := fun e => (hU (a e p)).2.inter (ho e)
  have mem : ∀ e, a e p ∈ W e := fun e => ⟨(hU (a e p)).1, ha e⟩
  obtain ⟨r, hr, w⟩ := common_windows h op mem
  refine ⟨r, hr, ?_⟩
  filter_upwards [w] with y hy
  refine ⟨fun e => (hy e).1, fun e z hz => ((hy e).2 z hz).2, ?_⟩
  intro u v hu hv
  have sub (e : E) : (A e).patch F y (u e) (v e) ⊆ W e :=
    patch_subset (F := F) (hy e).2 (hu e) (hv e)
  refine ⟨fun e => (sub e).trans inter_subset_right, ?_⟩
  intro i k hik
  have d : Disjoint (U (a i p)) (U (a k p)) :=
    sep (mem_range_self i) (mem_range_self k) (hi.ne hik)
  exact d.mono ((sub i).trans inter_subset_left) ((sub k).trans inter_subset_left)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
