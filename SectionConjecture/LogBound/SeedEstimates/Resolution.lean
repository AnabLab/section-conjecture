import SectionConjecture.LogBound.SeedEstimates.Nets

/-!
# A common resolution from the external motion

Proof-SeedSquare §4. The side bounds come at one fixed phase at a
time. Take the finite intersection for one coarse net first. It
bounds the diagonal on the whole torus by the uniform modulus of
the moving edge. Only then choose the finer resolution used in the
mean-square estimate. The exit measure may vary with the cast.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds DiagramBounds
open Schanuel Presentation CAT VolumeComparison
open scoped Alphabet NNReal

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r}
    {A δ : ℝ} {L : Filter (Study.Cast r)}

/-- Variation of the external edge in macro units, uniformly over
the replicas. -/
def Motion (s : Study r) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ n θ θ', dist θ' θ ≤ ρ →
    dist (s.moved n θ) (s.moved n θ') / uMac F.k n ≤ ε

namespace Motion

/-- The distance to the fixed edge inherits the same modulus. -/
theorem diagonal (h : Motion s) (hk : 1 < F.k) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n θ θ', dist θ' θ ≤ ρ →
      |s.diag n θ - s.diag n θ'| ≤ ε := by
  obtain ⟨ρ, hρ, hm⟩ := h _ he
  refine ⟨ρ, hρ, fun n θ θ' hθ => ?_⟩
  rw [s.diag_eq, s.diag_eq, ← sub_div, abs_div, abs_of_pos (uMac_pos hk _)]
  rw [dist_comm (s.edge n), dist_comm (s.edge n)]
  exact (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (uMac_pos hk _).le).trans
    (hm n θ θ' hθ)

/-- Continuity at each replica, before evaluating any cast. -/
theorem continuous (h : Motion s) (hk : 1 < F.k) (n : ℕ) :
    Continuous (s.diag n) := by
  refine Metric.continuous_iff.mpr fun θ ε he => ?_
  obtain ⟨ρ, hρ, hm⟩ := h.diagonal hk (half_pos he)
  refine ⟨ρ, hρ, fun θ' hh => ?_⟩
  rw [dist_comm, Real.dist_eq]
  exact (hm n θ θ' hh.le).trans_lt (half_lt_self he)

/-- A single coarse net pays for the supremum of the diagonal on
all phases, even with phase-dependent thresholds on the sides. -/
theorem bounded (h : Motion s) (hk : 1 < F.k) (scale : s.MeshScale)
    (amp : ∀ᶠ b in L, s.amp b.n ≤ A)
    (sides : ∀ θ, ∀ᶠ b in L, Sides s δ b θ) :
    ∀ᶠ b in L, ∀ θ, |s.diag b.n θ| ≤ 1 + √(2 * A ^ 2 + 2 * δ) := by
  obtain ⟨ρ, hρ, hm⟩ := h.diagonal hk one_pos
  obtain ⟨m, hm'⟩ := exists_net (X := Torus) hρ
  filter_upwards [amp, (eventually_all_finset m).mpr fun θ _ => sides θ] with b hb hs θ
  obtain ⟨y, hy, hn⟩ := hm' θ
  have hy' := (hs y hy).upper scale
  have hv : s.amp b.n ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (s.amp_nonneg hk _) hb 2
  have hu : |s.diag b.n y| ≤ √(2 * A ^ 2 + 2 * δ) := by
    exact Real.abs_le_sqrt (hy'.trans (by linarith only [hv]))
  have hw := (abs_sub_abs_le_abs_sub (s.diag b.n θ) (s.diag b.n y)).trans (hm b.n θ y hn)
  linarith only [hw, hu]

/-- The refined net controls variation of the square, at every
cast in a single tail. -/
theorem resolution (h : Motion s) (hk : 1 < F.k) (scale : s.MeshScale)
    (amp : ∀ᶠ b in L, s.amp b.n ≤ A)
    (sides : ∀ θ, ∀ᶠ b in L, Sides s δ b θ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ b in L, Resolution s b ρ η := by
  let C := 1 + √(2 * A ^ 2 + 2 * δ)
  have hc : 0 < 2 * C := by unfold C; positivity
  obtain ⟨ρ, hρ, hm⟩ := h.diagonal hk (div_pos hη hc)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h.bounded hk scale amp sides] with b hb
  refine ⟨h.continuous hk _, fun θ θ' near => ?_⟩
  rw [sq_sub_sq, abs_mul]
  have hu : |s.diag b.n θ + s.diag b.n θ'| ≤ 2 * C :=
    (abs_add_le ..).trans (by rw [two_mul]; exact add_le_add (hb θ) (hb θ'))
  exact (mul_le_mul hu (hm b.n θ θ' near) (abs_nonneg _) hc.le).trans
    (mul_div_cancel₀ η hc.ne').le

end Motion

/-- From the pointwise side estimates and the conditional diagonal
lower bound to the per-wire tests for both kinds of seed. -/
theorem tests_of_motion {K : ℝ≥0} {τ : ℝ}
    (hk : 1 < F.k) (hl : 0 ≤ s.J) (hh : 0 ≤ s.J') (h : Motion s)
    (amp : ∀ᶠ b in L, s.amp b.n ≤ A)
    (hδ : 0 < δ) (tiny : 3 * ((6 + 5 * K) * (2 * δ)) ≤ τ ^ 2)
    (sides : ∀ θ, ∀ᶠ b in L, Sides s δ b θ)
    (lower : ∀ᶠ b in L, Lower s b K (2 * δ)) :
    Tests s L A τ := by
  obtain ⟨ρ, hρ, hc⟩ := h.resolution hk (s.ruler hk hl hh) amp sides
    (show 0 < 2 * δ by positivity)
  exact ⟨hl, hh, amp, δ, ρ, K, hδ.le, hρ, tiny, hc.and lower, sides⟩

end
end SectionConjecture.LogBound.SeedEstimates
