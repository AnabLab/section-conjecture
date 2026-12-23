import SectionConjecture.LogBound.ScheduleFields.Uniform
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakageProofs

/-!
# The realized cost at the chosen replica

[M, lines 7967–7984 and 8021–8047], Appendix A,
erratum A-1, steps 2–4. The field uses half of the raw
budget. The other half is available when realizing the
finite list of tests.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

omit [Digit] in
/-- Convert a small normalized cost to an upper bound
in raw units, without any restriction on the degree. -/
theorem half {k η : ℝ} (hk : 1 < k) (hη : 0 < η)
    {x : Holes.FieldEnergy} (h : x.error k / η + η ≤ 2 * η) :
    x.modified / x.degree ≤ η ^ 2 * (k * Real.log k) / 2 := by
  have hd : 0 < (x.degree : ℝ) := by exact_mod_cast x.deg_pos
  have hr := Real.log_pos hk
  have hk' := zero_lt_one.trans hk
  have he := (div_le_iff₀ hη).mp (show x.error k / η ≤ η by linarith)
  rw [Holes.FieldEnergy.error] at he
  have h₀ := (div_le_iff₀ (by positivity)).mp he
  apply (div_le_iff₀ hd).mpr
  linarith only [h₀]

omit [Digit] in
/-- It is enough to realize the energy to within the remaining
half budget at this replica. The replica size is 2^n. -/
theorem realized {k η J : ℝ} {n : ℕ} (hk : 1 < k) (hη : 0 < η)
    {x : Holes.FieldEnergy} (h : x.error k / η + η ≤ 2 * η)
    (test : J / 2 ^ n ≤ x.modified / x.degree + η ^ 2 * (k * Real.log k) / 2) :
    J / 2 ^ n ≤ η ^ 2 * k * Real.log k := by
  linarith only [half hk hη h, test]

omit [Digit] in
/-- The physical leakage per mode and dimension in signal units,
including the stake and the translation charge. -/
theorem signal_bound {k η J ℓ M u : ℝ} {n : ℕ} (hk : 1 < k) (hη : 0 < η)
    {x : Holes.FieldEnergy} (h : x.error k / η + η ≤ 2 * η)
    (test : J / 2 ^ n ≤ x.modified / x.degree + η ^ 2 * (k * Real.log k) / 2)
    (price : Receipt M k η n u ℓ J) :
    ℓ / signal k n ≤ (1 + M / 4) * η := by
  exact (price.signal_bound (sq_nonneg η) (realized hk hη h test)).trans_eq
    (by rw [add_mul, one_mul, sq, mul_div_cancel_right₀ _ hη.ne'])

end
end SectionConjecture.LogBound.ScheduleFields
