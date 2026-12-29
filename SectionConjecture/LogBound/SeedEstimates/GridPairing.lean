import SectionConjecture.LogBound.SeedEstimates.MarkerBank
import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.TimeBound
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalActivation

/-!
# One period-family bound on every band of the moving grid
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel Filter Topology
open Transport Transport.PeriodCalibration MumfordTate.Spec
open scoped Grid Alphabet

variable [OriginalSpaceLaws] [Arena.Facts]
    {α : Type} {k : α → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}

/-- With one spare grid step, a sufficiently slow common amplitude works
for every pairing of bounded weight and rank, on all regions at once.
The error coefficient may be fixed after choosing the amplitude. -/
theorem grid_pairing {s : ℕ → ℝ} {b : Bond}
    (grid : PeriodBounds.Grid.All (sequence a grows).K N s b W)
    {η : α → ℝ} (positive : ∀ i, 0 < η i) (small : Tendsto η U (𝓝 0))
    (edge : ∀ᶠ i in U, ∀ j : ℤ, j.natAbs < N →
      Protocol.edgeH (Vec.line W i 0) j ≤ (η i)^2 * (Real.log (k i) / k i))
    (d h : ℕ) {D ε : ℝ} (speed : ∀ n ≤ d, s n + 1 ≤ D) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ (L : TensorBand), Fintype.card L.n ≤ d →
      ∀ B : Pairing L.n, B.L < N →
        PairingBounds L B (a := a i) (Vec.line W i 0) D (ε * η i) h := by
  -- Only the rank enters the two costs, so take this intersection before choosing L.
  have costs (n : ℕ) : ∀ᶠ i in U, force n ≤ Real.exp (k i / 2) ∧
      force n * ((h + 1 : ℝ)^2 * tide) * η i ≤ ε := by
    have up := Real.tendsto_exp_atTop.comp (grows.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have down := small.const_mul (force n * ((h + 1 : ℝ)^2 * tide))
    rw [mul_zero] at down
    exact (up.eventually_ge_atTop _).and (down.eventually (ge_mem_nhds he))
  filter_upwards [edge, grows.eventually_gt_atTop 1,
    (eventually_all_finite (Set.finite_Iic d)).mpr fun n _ => costs n]
    with i hedge hk hcost L hL B hB
  have inside (j : ℤ) (hj : j.natAbs ≤ B.L) : PeriodBounds.Grid.In N (j, 0 - j) := by
    simp only [PeriodBounds.Grid.In]
    omega
  have hk₀ := (zero_lt_one.trans hk).le
  have hlog := div_nonneg (Real.log_pos hk).le hk₀
  obtain ⟨hforce, hfee⟩ := hcost (Fintype.card L.n) hL
  refine ⟨(grid.close _ i (inside 0 (by simp))).atUnit,
    fun j hj => grid.maxwell _ i (inside j hj),
    Real.exp (s (Fintype.card L.n) * k i), (η i)^2 * (Real.log (k i) / k i),
    (Real.exp_pos _).le, mul_nonneg (sq_nonneg _) hlog,
    fun j hj => hedge j (hj.trans_lt hB), ?_, ?_, ?_⟩
  · intro p hp
    rw [← Nat.card_eq_fintype_card]
    exact grid.rate (fun x => (p x, 0 - p x)) i (fun x => inside _ (hp x))
  · refine (mul_le_mul_of_nonneg_right hforce (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, halfStep, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (speed _ hL) hk₀]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfee (positive i).le) hlog)
    unfold power
    ring

end SectionConjecture.LogBound.SeedEstimates.HodgeState
