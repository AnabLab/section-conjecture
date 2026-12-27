import SectionConjecture.LogBound.PlaneAnchor.PairedReadings
import SectionConjecture.LogBound.PlaneAnchor.CylinderLabels

/-!
# Read a zero-residue reference split through its two actual seam labels

Choose the radius of the two branch germs independently of the reference
split. Only the two cuts have to lie inside both domains. The constant
logarithm is arbitrary, including the one chosen in paired_readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Metric

private def Split.narrow {ι : Type} [Fintype ι] {f : (ι → ℂ) × ℂ × ℂ → ℂ}
    (D : Split f) {r : ℝ} (hr : 0 < r) : Split f where
  r := min D.r r
  pos := lt_min D.pos hr
  A := D.A
  Q := D.Q
  form := D.form.mono (ball_subset_ball (min_le_left _ _))
  prim := D.prim.mono (ball_subset_ball (min_le_left _ _))
  coeff := fun z hz => D.coeff z (ball_subset_ball (min_le_left _ _) hz)
  eqn := fun z hz => D.eqn z (ball_subset_ball (min_le_left _ _) hz)

variable {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    {F : Pencil S G} {p : S} {C : E → Chart S G} {k : G}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {s : ℝ}

/-- Apply to the last equality pair in Charts.paired_readings with W the
reference window. The two values at zero are on different branches. -/
theorem ReadingWindow.exact_cut (W : ReadingWindow F C p k B s) (e : E) (j : J)
    {U V : ℂ → ℂ} {H : ℂ × ℂ → ℂ} {r : ℝ}
    (h0 : (C e).density (B j) ((p, k, 0), 0) = 0)
    (hr : 0 < r) (cu : ContinuousOn U (ball 0 r)) (cv : ContinuousOn V (ball 0 r))
    (axes : ∀ z : ℂ, ‖z‖ < r → z ≠ 0 →
      U z = H ((C e).xy ((p, k, 0), z, 0)) ∧
      V z = H ((C e).xy ((p, k, 0), 0, z)) ∧
      HasDerivAt U ((C e).density (B j) ((p, k, 0), z, 0) / z) z ∧
      HasDerivAt V (-(C e).density (B j) ((p, k, 0), 0, z) / z) z)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (bu : ‖u‖ < min s r) (bv : ‖v‖ < min s r) (c : ℂ) :
    (W.split e j).finitePart 0 u v 0 c =
      (U 0 - H ((C e).lower (p, k, 0) u 1)) +
      (H ((C e).upper (p, k, 0) v 1) - V 0) := by
  let D := (W.split e j).narrow hr
  obtain ⟨us, ur⟩ := lt_min_iff.mp bu
  obtain ⟨vs, vr⟩ := lt_min_iff.mp bv
  have su : ‖u‖ < D.r := lt_min (us.trans (W.bound e j)) ur
  have sv : ‖v‖ < D.r := lt_min (vs.trans (W.bound e j)) vr
  have sub : D.r ≤ r := min_le_right _ _
  have h := D.finitePart_endpoints (p := 0) (by simpa using D.pos) su sv
    (by simp only [pulled, map_zero, add_zero]; exact h0)
    (cu.mono (ball_subset_ball sub)) (cv.mono (ball_subset_ball sub))
    (fun z hz hn => by
      simpa [pulled] using (axes z (hz.trans_le sub) hn).2.2.1)
    (fun z hz hn => by
      simpa [pulled] using (axes z (hz.trans_le sub) hn).2.2.2) c
  rw [(axes u ur hu).1, (axes v vr hv).2.1] at h
  simpa [Chart.lower, Chart.upper, D, Split.narrow, Split.finitePart] using h

end SectionConjecture.LogBound.PlaneAnchor.Node
