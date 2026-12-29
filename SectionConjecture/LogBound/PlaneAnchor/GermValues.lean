import SectionConjecture.LogBound.PlaneAnchor.FaceValues

/-!
# Comparing crossing values from the germ at the node

Equality at the level of analytic germs gives equality throughout the
common bidisc. In particular it controls both branches up to the cuts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Split

open Metric Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) × ℂ × ℂ → ℂ} {g : (κ → ℂ) × ℂ × ℂ → ℂ}
    (D : Split f) (D' : Split g) {p : ι → ℂ} {p' : κ → ℂ} {a b : ℂ}

private lemma form_slice (hp : ‖p‖ < D.r) {r : ℝ} (hr : r ≤ D.r) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => f (p, z)) (ball 0 r) := by
  intro z hz
  have hm : (p, z) ∈ ball 0 D.r := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt hp ((mem_ball_zero_iff.mp hz).trans_le hr)
  exact (D.form _ hm).comp (analyticAt_const.prod analyticAt_id)

/-- For equal density germs at the node the slopes agree. The finite crossing
values can differ only by the residue times the change of logarithm. -/
theorem face_of_germ (hp : ‖p‖ < D.r) (hp' : ‖p'‖ < D'.r)
    (ha : ‖a‖ < min D.r D'.r) (hb : ‖b‖ < min D.r D'.r)
    (h : ∀ᶠ z : ℂ × ℂ in 𝓝 0, f (p, z) = g (p', z)) (l l' : ℂ) :
    D.finitePart p a b 0 l - D'.finitePart p' a b 0 l' = (l - l') * f (p, 0, 0) ∧
    D.slope p 0 = D'.slope p' 0 := by
  have hr := lt_min D.pos D'.pos
  have eq := (D.form_slice hp (min_le_left D.r D'.r)).eqOn_of_preconnected_of_eventuallyEq
    (D'.form_slice hp' (min_le_right D.r D'.r)) (convex_ball ..).isPreconnected
    (mem_ball_self hr) h
  refine D.face_compare D' hp hp' ha hb (fun u hu => ?_) (fun v hv => ?_) l l'
  · exact eq (x := (u, 0)) (by simp [Prod.norm_def, hu])
  · exact eq (x := (0, v)) (by simp [Prod.norm_def, hv])

end SectionConjecture.LogBound.PlaneAnchor.Node.Split
