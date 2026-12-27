import SectionConjecture.LogBound.TraceCharts.LineDisks
import SectionConjecture.LogBound.TraceCharts.StepBounds

/-!
# Line radii from bounds on regular functions

Trmark 437–483. On the larger open a step between two path vertices may be longer than the line
disks, so the step bound carries `H = max 1 (‖δ‖ / r)` at each end (`op_step_of_lineSheets`).
Bounds on regular functions bound both `r` and `δ`. For each hole `i`, `(w − i)⁻¹` is a regular
function on the punctured line. If it is bounded by `E` at a complex point `x`, the disk of radius
`E⁻¹` about `x(w)` misses the holes (`inv_le_dist_hole`), so the line sheet through `x` exists on
that disk. Then `H = max 1 (‖δ‖ E)` (`op_step_of_bounds`), and if `w` is also bounded by `E` at
both ends, `H ≤ 2 E ²` (`max_le_of_bounds`). With `E = exp (C (1 + L))`, the form in which
`Cut.algebra_le` of #2707 bounds regular functions, this gives `log H = O(1 + L)`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric OAI.NumberTheory.Transcendence Schanuel.ThermalPrice
open PeriodBounds MarkedSystems HodgeBounds

variable {A G : Type} [CommRing A] [Group G] {D : PuncturedLineData A} {F : Torsor D.B G}

/-- The regular function `(w − i)⁻¹` of a hole `i`, on the torsor. -/
def holeInv (i : A) (hi : i ∈ D.holes) : F :=
  algebraMap D.B F ↑(D.w_clear i hi).unit⁻¹

/-- **The holes are far** where their inverse functions are small: if `‖x((w − i)⁻¹)‖ ≤ E` with
`E > 0`, then `x(w)` is at distance at least `E⁻¹` from `x(i)`. -/
theorem inv_le_dist_hole (x : F →+* ℂ) {E : ℝ} (hE : 0 < E) {i : A} (hi : i ∈ D.holes)
    (h : ‖x (holeInv (F := F) i hi)‖ ≤ E) :
    E⁻¹ ≤ ‖x (Jet.coord D F) - x (Jet.origin D F i)‖ := by
  set u := (D.w_clear i hi).unit
  have hu : x (algebraMap D.B F ↑u) * x (holeInv (F := F) i hi) = 1 := by
    rw [holeInv, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have he : x (algebraMap D.B F ↑u) = x (Jet.coord D F) - x (Jet.origin D F i) := by
    simp [u, Jet.coord, Jet.origin]
  rw [← he]
  have hn : ‖x (algebraMap D.B F ↑u)‖ * ‖x (holeInv (F := F) i hi)‖ = 1 := by
    rw [← norm_mul, hu, norm_one]
  have hpos : 0 < ‖x (holeInv (F := F) i hi)‖ := by
    rcases (norm_nonneg (x (holeInv (F := F) i hi))).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hn
      exact absurd hn zero_ne_one
  rw [inv_le_comm₀ hE (by nlinarith)]
  calc (‖x (algebraMap D.B F ↑u)‖)⁻¹ = ‖x (holeInv (F := F) i hi)‖ := by
        exact inv_eq_of_mul_eq_one_right hn
    _ ≤ E := h

variable {U : Type} [Fintype G] [Fintype U] [DecidableEq U]

/-- **A step between points with bounded regular functions.** Let the inverse hole functions be
bounded by `E` at both endpoints, and let the frame functions be bounded by `Mp`, `Mq` at the
complex points with the base of `p`, resp. `q`, whose line coordinate is within `E⁻¹` of theirs.
Then the normalized step has operator norm at most the bound of `op_step_of_lineSheets` with
`H = max 1 (‖q(w) − p(w)‖ E)` at both ends. -/
theorem op_step_of_bounds [IsDomain A] (fr : Jet.Kit D F) (σ : qbar →+* ℂ)
    (ρ : G → Equiv.Perm U) (p q : F →+* ℂ) (d m : ℕ) {E Mp Mq : ℝ} (hE : 0 < E)
    (hMp0 : 0 ≤ Mp) (hMq0 : 0 ≤ Mq)
    (hpi : ∀ i (hi : i ∈ D.holes), ‖p (holeInv (F := F) i hi)‖ ≤ E)
    (hqi : ∀ i (hi : i ∈ D.holes), ‖q (holeInv (F := F) i hi)‖ ≤ E)
    (hMp : ∀ φ : F →+* ℂ, (∀ a, φ (Jet.origin D F a) = p (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - p (Jet.coord D F)‖ < E⁻¹ → ∀ i g, ∀ c ∈ fr.F' i g, ‖φ c.2‖ ≤ Mp)
    (hMq : ∀ φ : F →+* ℂ, (∀ a, φ (Jet.origin D F a) = q (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - q (Jet.coord D F)‖ < E⁻¹ → ∀ i g, ∀ c ∈ fr.F i g, ‖φ c.2‖ ≤ Mq) :
    Op (Jet.step D F fr σ ρ p q true d m)
      ((d + m) * 2 ^ m * (m * (frameWeight D F σ fr.F * Mq) *
          max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ * E) ^ m *
        ((m + d) * 2 ^ d * (d * (frameWeight D F σ fr.F' * Mp) *
          max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ * E) ^ d)))) := by
  have hr : 0 < E⁻¹ := inv_pos.mpr hE
  obtain ⟨sp, hp, hdp, hbp⟩ := exists_lineSheet p hr fun i hi => inv_le_dist_hole p hE hi (hpi i hi)
  obtain ⟨sq, hq, hdq, hbq⟩ := exists_lineSheet q hr fun i hi => inv_le_dist_hole q hE hi (hqi i hi)
  have hdiv : ‖q (Jet.coord D F) - p (Jet.coord D F)‖ * E =
      ‖q (Jet.coord D F) - p (Jet.coord D F)‖ / E⁻¹ := by
    rw [div_inv_eq_mul]
  rw [hdiv]
  refine op_step_of_lineSheets D F fr σ ρ hp hq d m hr hr hMp0 hMq0
    (fun _ _ c _ => hdp c.2) (fun i g c hc t ht => ?_) (fun _ _ c _ => hdq c.2)
    (fun i g c hc t ht => ?_)
  · obtain ⟨hb, hc'⟩ := hbp t ht
    refine hMp (sp t) hb ?_ i g c hc
    rw [hc', add_sub_cancel_left]
    simpa using ht
  · obtain ⟨hb, hc'⟩ := hbq t ht
    refine hMq (sq t) hb ?_ i g c hc
    rw [hc', add_sub_cancel_left]
    simpa using ht

omit [Fintype G] [Fintype U] [DecidableEq U] in
/-- If the line coordinate is also bounded by `E ≥ 1` at both ends, then `H ≤ 2 E ²`. -/
theorem max_le_of_bounds (p q : F →+* ℂ) {E : ℝ} (hE : 1 ≤ E) (hp : ‖p (Jet.coord D F)‖ ≤ E)
    (hq : ‖q (Jet.coord D F)‖ ≤ E) :
    max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ * E) ≤ 2 * E ^ 2 := by
  have hδ : ‖q (Jet.coord D F) - p (Jet.coord D F)‖ ≤ 2 * E :=
    (norm_sub_le _ _).trans (by linarith)
  refine max_le (by nlinarith) ?_
  calc ‖q (Jet.coord D F) - p (Jet.coord D F)‖ * E ≤ 2 * E * E := by gcongr
    _ = 2 * E ^ 2 := by ring

end
end SectionConjecture.LogBound.TraceCharts
