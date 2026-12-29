import SectionConjecture.LogBound.SeedEstimates.ExcursionPath

/-!
# Edges of the closed moving tour at its actual phases
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open MarkedCharts DiagramBounds FourierGates VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Real

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ}

/-- Trcal 246–258. Fixed separation on the interior list and an
exponential lower bound on the cusp radius give the affine hole and
edge bounds, uniformly in the vertical angle. -/
theorem thin_edges (wet : w.Wet) (x θ : Circle)
    {U : TopologicalSpace.Opens ℂ} {D k r : ℝ}
    (holes : ∀ z : ℂ, z ∈ U ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h)
    (long : 2 ≤ w.r.n)
    (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (margin : Margin w.S (foot wet x) r) (depth : 4 * exp (-ℓ.S false) ≤ r)
    (room : exp (-D*k) ≤ exp (-ℓ.S false))
    (size : ‖foot wet x w.S.c‖ + 1 ≤ D)
    (inside : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      let z := foot wet x (w.r.centre j)
      ‖z‖ ≤ D ∧ r ≤ dist z (foot wet x w.S.c) ∧
        ∀ h ∈ w.S.C.holes, r ≤ dist z (foot wet x h))
    (apart : ∀ j : Fin w.r.n, j.castSucc ≠ 0 → j.succ ≠ Fin.last w.r.n →
      r ≤ dist (foot wet x (w.r.centre j.castSucc)) (foot wet x (w.r.centre j.succ))) :
    ∀ j : Fin w.r.n, Edges U (lift wet x θ j.castSucc (Jet.coord w.S.C w.M.F))
      (lift wet x θ j.succ (Jet.coord w.S.C w.M.F)) D k := by
  let p := fun j => lift wet x θ j (Jet.coord w.S.C w.M.F)
  let c := foot wet x w.S.c
  have rim : dist (p 0) c = exp (-ℓ.S false) := by
    unfold p c
    rw [(lift_rim wet start arc x θ).2, dist_eq_norm, add_sub_cancel_left, norm_div,
      Circle.norm_coe, div_one, Complex.norm_of_nonneg (exp_nonneg _)]
  have last : p (Fin.last w.r.n) = p 0 := by
    simp only [p, lift, evalMarkings_apply, marks, substMarking_apply, closed]
  have centre (j) (hj : j ≠ 0) (hl : j ≠ Fin.last w.r.n) :
      p j = foot wet x (w.r.centre j) := by
    rw [← lift_base wet x θ j, RingHom.comp_apply]
    change eval σ _ (w.s.run ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w))) =
      eval σ _ (w.s.run ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A
        (algebraMap w.S.A w.S.C.B (w.r.centre j)))))
    rw [(w.γ j).2.line, (w.γ j).2.base, vertexLine, middle j hj hl,
      Polynomial.eval₂_zero, add_zero]
  have small : exp (-D*k) ≤ r := by linarith only [room, depth, exp_pos (-ℓ.S false)]
  -- Moving the cusp by one radius still leaves room for the open ball.
  have far (z : ℂ) (hz : r ≤ dist z c) : exp (-D*k) ≤ dist z (p 0) := by
    linarith only [hz, dist_triangle z (p 0) c, rim, room, depth, exp_pos (-ℓ.S false)]
  have first : ‖p 0‖ ≤ D ∧ ∀ h ∈ w.S.C.holes, exp (-D*k) ≤ dist (foot wet x h) (p 0) := by
    constructor
    · change ‖c‖ + 1 ≤ D at size
      rw [dist_eq_norm] at rim
      linarith only [size, norm_sub_norm_le (p 0) c, rim, depth, margin.1]
    intro h hh
    rcases (margin.2 h hh).1 with e | sep
    · rw [e, dist_comm]
      exact room.trans_eq rim.symm
    · exact far _ (by rw [dist_eq_norm]; exact sep)
  have clear (j) : ‖p j‖ ≤ D ∧ ∀ h ∈ w.S.C.holes, exp (-D*k) ≤ dist (foot wet x h) (p j) := by
    by_cases hj : j = 0
    · exact hj.symm ▸ first
    by_cases hl : j = Fin.last w.r.n
    · rw [hl, last]
      exact first
    rw [centre j hj hl]
    exact ⟨(inside j hj hl).1, fun h hh => by
      rw [dist_comm]
      exact small.trans ((inside j hj hl).2.2 h hh)⟩
  have ball (j) : Metric.ball (p j) (exp (-D*k)) ⊆ (U : Set ℂ) := by
    intro z hz
    apply (holes z).mpr
    rintro h hh rfl
    exact (not_lt.mpr ((clear j).2 h hh)) (Metric.mem_ball.mp hz)
  intro j
  refine ⟨(clear j.castSucc).1, (clear j.succ).1, ball _, ball _, ?_⟩
  change exp (-D*k) ≤ dist (p j.castSucc) (p j.succ)
  by_cases hj : j.castSucc = 0
  · have hl : j.succ ≠ Fin.last w.r.n := by
      intro he
      have h₀ : j.val = 0 := congrArg Fin.val hj
      have h₁ : j.val + 1 = w.r.n := congrArg Fin.val he
      omega
    rw [hj, centre _ (Fin.succ_ne_zero _) hl, dist_comm]
    exact far _ (inside _ (Fin.succ_ne_zero _) hl).2.1
  rw [centre _ hj (Fin.castSucc_ne_last _)]
  by_cases hl : j.succ = Fin.last w.r.n
  · rw [hl, last]
    exact far _ (inside _ hj (Fin.castSucc_ne_last _)).2.1
  rw [centre _ (Fin.succ_ne_zero _) hl]
  exact small.trans (apart j hj hl)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
