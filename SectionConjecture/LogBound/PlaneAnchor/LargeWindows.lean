import SectionConjecture.LogBound.PlaneAnchor.DisjointWindows
import SectionConjecture.LogBound.PlaneAnchor.OpenPatch

/-!
# Disjoint open chart domains before choosing cuts

Use a single radius for the closed windows at every edge. Their strict
interiors are open in the total affine family. Every smaller closed cut,
including both of its seams, stays inside its own open domain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology Set

variable {S G E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {A : E → Chart S G} {a : E → S → ℂ × ℂ} {p : S} {g : G}
    {U : Set (S × G × ℂ)} {y : S × G × ℂ} {r : ℝ}

/-- One closed window per edge over the same parameter domain. -/
structure LargeWindows (A : E → Chart S G) (F : Pencil S G)
    (U : Set (S × G × ℂ)) (r : ℝ) : Prop where
  pos : 0 < r
  window : ∀ e y, y ∈ U → (A e).Window F y r
  germs : ∀ e y, y ∈ U → (A e).BoxGerms F y r
  analytic : ∀ e y, y ∈ U → AnalyticAt ℂ (A e).h y
  nonzero : ∀ e y, y ∈ U → (A e).h y ≠ 0
  apart : ∀ y ∈ U, ∀ i k, i ≠ k →
    Disjoint ((A i).patch F y (r : ℂ) (r : ℂ)) ((A k).patch F y (r : ℂ) (r : ℂ))

/-- The smoothing units vary continuously on the common domain. -/
theorem LargeWindows.continuousOn (H : LargeWindows A F U r) (e : E) :
    ContinuousOn (A e).h U :=
  fun y hy => (H.analytic e y hy).continuousAt.continuousWithinAt

/-- The open domains can be restricted to any smaller parameter set. -/
theorem LargeWindows.isOpen_strictLocus (H : LargeWindows A F U r)
    {V : Set (S × G × ℂ)} (hV : V ⊆ U) (e : E) :
    IsOpen ((A e).strictLocus F V (r : ℂ) (r : ℂ)) := by
  have hr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg H.pos.le]
  exact Chart.isOpen_strictLocus (U := V) (fun y hy => H.germs e y (hV hy)) hr.le hr.le

/-- Preserve additional neighbourhood conditions in both coordinate systems.
In particular, any prescribed inverse formula near a centre holds as a germ
at every point of its closed window. The radius is chosen before the cuts. -/
theorem large_windows [Finite E] (h : ∀ e, (A e).At F p (a e) g)
    (hi : Function.Injective fun e => a e p)
    {P Q : E → (S × G × ℂ) × ℂ × ℂ → Prop}
    (hp : ∀ e, ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), a e p), P e t)
    (hq : ∀ e, ∀ᶠ t in 𝓝 ((p, g, (0 : ℂ)), (0 : ℂ × ℂ)), Q e t) :
    ∃ (r : ℝ) (U : Set (S × G × ℂ)), IsOpen U ∧ (p, g, (0 : ℂ)) ∈ U ∧
      LargeWindows A F U r ∧ ∀ e y, y ∈ U → ∀ z : ℂ × ℂ, ‖z‖ ≤ r →
        (∀ᶠ t in 𝓝 (y, (A e).xy (y, z)), P e t) ∧ (∀ᶠ t in 𝓝 (y, z), Q e t) := by
  obtain ⟨s, hs, sep⟩ := disjoint_windows (V := fun _ => univ) h hi
    (fun _ => isOpen_univ) (fun _ => mem_univ _)
  choose ρ hρ w using fun e =>
    (h e).uniform_window (hp e).eventually_nhds (hq e).eventually_nhds
  choose σ hσ b using fun e => (h e).window_germs
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, t < min (ρ e) (σ e) :=
    eventually_all.mpr fun e =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (hρ e) (hσ e)))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have bd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < s := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)
  obtain ⟨r, hr, hrs, bound⟩ := (pos.and (bd.and small)).exists
  have units : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ e, AnalyticAt ℂ (A e).h y ∧ (A e).h y ≠ 0 :=
    eventually_all.mpr fun e =>
      (h e).unit.eventually_analyticAt.and ((h e).unit.continuousAt.eventually_ne (h e).nonzero)
  obtain ⟨U, hU, ho, h₀⟩ := mem_nhds_iff.mp
    (sep.and ((eventually_all.mpr w).and ((eventually_all.mpr b).and units)))
  refine ⟨r, U, ho, h₀, ⟨hr, fun e y hy => ((hU hy).1.1 e).shrink hrs.le,
    ?_, fun e y hy => ((hU hy).2.2.2 e).1, fun e y hy => ((hU hy).2.2.2 e).2, ?_⟩, ?_⟩
  · intro e y hy z hz
    exact ((hU hy).2.2.1 e).2 z (hz.trans (lt_min_iff.mp (bound e)).2.le)
  · intro y hy
    have hle : ‖(r : ℂ)‖ ≤ s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact hrs.le
    exact ((hU hy).1.2.2 (fun _ => (r : ℂ)) (fun _ => (r : ℂ)) (fun _ => hle) (fun _ => hle)).2
  · intro e y hy z hz
    exact ((hU hy).2.1 e).2 z (hz.trans (lt_min_iff.mp (bound e)).1.le)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
