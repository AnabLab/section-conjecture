import SectionConjecture.LogBound.SeedEstimates.CuspWindow

/-!
# Displaced points in the prescribed neighbourhood

Trmark 155–220. Keep one disk per centre and evaluate on that disk,
including at zero. The algebraic point on the ordered hall is
obtained by following the same rooted ray. Neither the degree nor
the root angle enters the choice of the neighbourhood.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspLine.DiskLift

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial Filter Topology Metric

variable {J : Hall} {R : Type} [CommRing R] [Algebra R[X] J.A]
    {ev : J.A →+* R} {C : Cage J} {L : Type} {b : L → J.A}
    {K : Set (L → ℂ)} {δ : ℝ} {χ : R →+* ℂ}

/-- The endpoint at a horizontal displacement fixes the ground field.
The cusp coordinate only enters the proof of that fact. -/
def point (D : DiskLift ev C b χ K δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (hc : C.cusp) (d : ℕ+) {s τ : ℂ} (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ) : J.Pt :=
  ⟨D.a s, fun x => by
    have h := DFunLike.congr_fun (D.path_field hc d hs hτ fixed 1) x
    rw [RingHom.comp_apply, RingHom.comp_apply, D.path_base] at h
    simpa using h⟩

variable {Y : Type} [PseudoMetricSpace Y] {ξ : Y → R →+* ℂ}
    (D : ∀ y, DiskLift ev C b (ξ y) K δ)

/-- Restrict the moving argument to the common closed disk. Its
continuity with the centre is the input from the disk family. -/
theorem inside (hδ : 0 < δ)
    (cont : Continuous fun z : Y × closedBall (0 : ℂ) δ => (D z.1).a z.2)
    (y₀ : Y) (x : J.Pt) (start : (ξ y₀).comp ev = x.toRingHom)
    (V : Set J.Pt) (mem : V ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∀ y, dist y y₀ < r →
      ∀ s : ℂ, ‖s‖ < r → ∀ p : J.Pt, p.toRingHom = (D y).a s → p ∈ V := by
  rw [Sol.isEmbedding.isInducing.nhds_eq_comap, Filter.mem_comap] at mem
  obtain ⟨U, hU, sub⟩ := mem
  let z₀ : Y × closedBall (0 : ℂ) δ := (y₀, ⟨0, mem_closedBall_self hδ.le⟩)
  have h := continuous_points.mp cont
  have pull : ∀ᶠ z : Y × closedBall (0 : ℂ) δ in 𝓝 z₀,
      (fun a => (D z.1).a z.2 a) ∈ U := by
    apply (continuous_pi h).tendsto z₀
    change U ∈ 𝓝 (fun a => (D y₀).a 0 a)
    rw [(D y₀).zero, start]
    exact hU
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp pull
  refine ⟨min r δ, lt_min hr hδ, min_le_right _ _, ?_⟩
  intro y hy s hs p hp
  have inDisk : s ∈ closedBall (0 : ℂ) δ :=
    mem_closedBall.mpr (by rw [dist_zero_right]; exact (lt_min_iff.mp hs).2.le)
  have near : (y, (⟨s, inDisk⟩ : closedBall (0 : ℂ) δ)) ∈ Metric.ball z₀ r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(lt_min_iff.mp hy).1, by
      change dist s (0 : ℂ) < r
      rw [dist_zero_right]
      exact (lt_min_iff.mp hs).1⟩
  apply sub
  change (fun a => p.toRingHom a) ∈ U
  rw [hp]
  exact ball near

end SectionConjecture.LogBound.SeedEstimates.CuspLine.DiskLift
