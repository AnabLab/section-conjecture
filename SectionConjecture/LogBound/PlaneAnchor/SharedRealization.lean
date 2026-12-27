import SectionConjecture.LogBound.PlaneAnchor.SharedWindow
import SectionConjecture.LogBound.PlaneAnchor.ReadingCylinder

/-!
# A common radius for the realizations and the centred density expansions

The box for differentiation and the primitive of each density may be
chosen before the cuts. The readings themselves are supplied afterwards,
so the two families can use the readings compared on the central face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology Set

variable {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    {F : Pencil S G} {p : S} {a : E → S → ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- One closed box radius lies strictly within the domain of each primitive. -/
structure ReadingWindow (F : Pencil S G) (C : E → Chart S G) (p : S) (k : G)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (s : ℝ) where
  boxes : ∀ᶠ y in 𝓝 (p, k, (0 : ℂ)), ∀ e, (C e).Box F y univ s
  analytic : ∀ e, AnalyticAt ℂ (C e).h (p, k, 0)
  split : ∀ e j, Split (pulled (parameterEquiv (S × G × ℂ)) (p, k, 0) ((C e).density (B j)))
  bound : ∀ e j, s < (split e j).r

namespace ReadingWindow

variable {C : E → Chart S G} {k : G} {s : ℝ} (W : ReadingWindow F C p k B s)
    {u v c : E → ℂ}

/-- The split for any edge and column is valid at both of its chosen cuts. -/
theorem split_bounds (hu : ∀ e, ‖u e‖ < s) (hv : ∀ e, ‖v e‖ < s) (e : E) (j : J) :
    ‖u e‖ < (W.split e j).r ∧ ‖v e‖ < (W.split e j).r :=
  ⟨(hu e).trans (W.bound e j), (hv e).trans (W.bound e j)⟩

include W in
/-- One neighbourhood for all logarithms and all edges of the prescribed readings. -/
theorem realize [Finite E] [Fintype J] (hu : ∀ e, ‖u e‖ < s) (hv : ∀ e, ‖v e‖ < s)
    (R : ∀ e, Reading (C e) p k B (u e) (v e) (c e)) :
    ∀ᶠ y in 𝓝 (p, k, (0 : ℂ)), ∀ τ, Complex.exp (spin * τ) = y.2.2 →
      ∀ e, Nonempty ((R e).Realization F y τ) := by
  have h (e : E) := (R e).realize (W.boxes.mono fun _ hy => hy e) (hu e).le (hv e).le
  filter_upwards [eventually_all.mpr h] with y hy τ hτ e
  exact (hy e).2.2 τ hτ

end ReadingWindow

variable [Finite E] [Fintype J]

/-- All sufficiently small radii work at the specified coefficient value. -/
theorem Charts.eventually_readingWindow (A : ∀ e, Charts F p (a e))
    (hf : ∀ e, F.Nodal p (a e)) (k : G)
    (hb : ∀ e j, AnalyticAt ℂ (B j) ((p, k, 0), a e p)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Nonempty (ReadingWindow F (fun e => (A e).chart k) p k B s) := by
  choose ρ hρ box using fun e =>
    ((A e).valid k).box (hf e) isOpen_univ (mem_univ _)
  let D : ∀ e j, Split (pulled (parameterEquiv (S × G × ℂ)) (p, k, 0)
      (((A e).chart k).density (B j))) := fun e j =>
    Classical.choice (exists_split (analyticAt_pulled (parameterEquiv (S × G × ℂ))
      (((A e).valid k).analyticAt_density (hb e j))))
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e, s < ρ e :=
    eventually_all.mpr fun e => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hρ e))
  have bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e j, s < (D e j).r :=
    eventually_all.mpr fun e => eventually_all.mpr fun j =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (D e j).pos)
  filter_upwards [small, bound] with s hs hd
  refine ⟨⟨?_, fun e => ((A e).valid k).unit, D, hd⟩⟩
  filter_upwards [eventually_all.mpr box] with y hy e
  exact ⟨(hy e).toWindow.shrink (hs e).le,
    fun z hz => (hy e).inside z (hz.trans (hs e).le),
    fun z hz => (hy e).regular z (hz.trans (hs e).le)⟩

/-- The moving and reference charts share one positive bound, independent
of the cuts and of the choice of logarithmic readings. -/
theorem Charts.shared_realization (A : ∀ e, Charts F p (a e))
    (hf : ∀ e, F.Nodal p (a e)) (g : G)
    (hb : ∀ e k j, AnalyticAt ℂ (B j) ((p, k, 0), a e p)) :
    ∃ s : ℝ, 0 < s ∧
      Nonempty (ReadingWindow F (fun e => (A e).chart g) p g B s) ∧
      Nonempty (ReadingWindow F (fun e => (A e).chart 0) p 0 B s) := by
  have pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h (k : G) := Charts.eventually_readingWindow (B := B) A hf k (fun e => hb e k)
  exact (pos.and ((h g).and (h 0))).exists

end SectionConjecture.LogBound.PlaneAnchor.Node
