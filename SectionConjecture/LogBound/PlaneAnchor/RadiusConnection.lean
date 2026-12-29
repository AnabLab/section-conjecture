import SectionConjecture.LogBound.PlaneAnchor.RadiusArcs

/-!
# Connecting the two radial legs through the measured exterior

In trperiod, Lemma `lem:gen`, the two paths joining branch points to
the exterior already prescribe their rim points. Lift the normalized
exterior path and use injectivity of the pinch on the exterior to
identify its actual endpoints. Retain the pauses where the legs meet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.RadiusArcs

open OAI.NumberTheory.Transcendence Analytic Necks
open scoped unitInterval

variable {D X Y O : Type} [TopologicalSpace D] [Plots D] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] {S F W : Set D}
    {b : S → ℂ → D} {r : ℝ} {f : C(Y, X)} {k : C(D, X)} (A : RadiusArcs b F r)

include A in
/-- The cut of a return on either component. The marked endpoints of
the exterior path are determined by the normalized branches at radius r. -/
theorem connect (c : C(↥W, O)) (near : C(O, Y))
    (outside : ∀ x, (∀ i, x ∉ b i '' Metric.ball 0 r) → x ∈ W)
    (pinch : ∀ z : W, f (near (c z)) = k z.val)
    (inj : Set.InjOn f (Set.range near))
    {s t u v : Y} (i j : S) (p : Path s t) (q : Path u v)
    (hp : t ∈ Set.range near) (hq : u ∈ Set.range near)
    (left : ∀ x, f (p x) = k (b i (r * (Clock.param (x : ℝ) : ℂ))))
    (right : ∀ x, f (q x) = k (b j (r * (Clock.param (1 - (x : ℝ)) : ℂ)))) :
    ∃ l : Leg near c t u, Nonempty (AffineArc f k F ((p.trans l.path).trans q) i.val j.val) := by
  let h := A.outgoing i p left
  let g := A.incoming j q right
  have ht : f t = k (b i r) := by
    simpa only [p.target, h.path.target] using h.read 1
  have hu : f u = k (b j r) := by
    simpa only [q.source, g.path.source] using g.read 0
  obtain ⟨l, ⟨a⟩⟩ := A.exterior c near outside pinch i j
    (s := t) (t := u)
    (fun z hz => inj ⟨_, rfl⟩ hp ((pinch z).trans ((congrArg k hz).trans ht.symm)))
    (fun z hz => inj ⟨_, rfl⟩ hq ((pinch z).trans ((congrArg k hz).trans hu.symm)))
  exact ⟨l, ⟨(h.trans a).trans g⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.RadiusArcs
