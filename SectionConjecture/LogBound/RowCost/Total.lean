import SectionConjecture.LogBound.RowCost.Common
import SectionConjecture.LogBound.RowCost.Arc

/-!
# A common bound before the window factors

Equations (23.1)–(23.3), Lemma 22.4 (`lem:fixed5`) and addendum
Lemma 21(e). The number m of reduced divisions is kept in the
trace contribution. A loss u in its exponent costs 2u there.
-/

namespace SectionConjecture.LogBound.RowCost

noncomputable section

open Filter Topology Scales Flags

variable {B : Band} {k u : ℝ}

/-- The arithmetic data at a particular exponent pair and cloud.
All inequalities are pointwise, so exponents, heights and records
can vary over the simultaneous list. -/
structure Input (B : Band) (k u : ℝ) where
  a : ℝ
  s : ℝ
  H : ℝ
  ρ : ℝ
  e : ℝ
  m : ℕ
  admitted : B.admits a s
  height : 1 ≤ H
  positive : 0 < ρ
  approximation : H / ρ ≤ k ^ B.α
  sheets : e ≤ B.upper + u
  reduced : k ^ (B.lambda₀ - u) ≤ (m : ℝ)

namespace Input

variable (x : Input B k u)

/-- The two terms of the internal estimate with the actual reduced order. -/
def internal := k ^ (-x.s) + k ^ (1 - x.s) / (x.m : ℝ) ^ 2

/-- The normalized total of the separate bounds, before fixed
multipliers or further subpower losses. -/
def total := common B k x.a x.s x.H x.ρ x.e + arch B k x.a x.s +
  localBound B k x.a x.s + x.internal

/-- The trace argument charges the reduction twice. -/
theorem internal_le (hk : 1 ≤ k) :
    x.internal ≤ k ^ (-x.s) + k ^ (1 - x.s - 2 * B.lambda₀ + 2 * u) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  have hm : k ^ (2 * (B.lambda₀ - u)) ≤ (x.m : ℝ) ^ 2 := by
    rw [two_mul, Real.rpow_add h, ← sq]
    exact pow_le_pow_left₀ (by positivity) x.reduced _
  rw [internal, show 1 - x.s - 2 * B.lambda₀ + 2 * u =
    1 - x.s - 2 * (B.lambda₀ - u) by ring, Real.rpow_sub h (1 - x.s)]
  gcongr

/-- Use the eight exponents of §23.5, with their multiplicities.
The bound is independent of all the remaining parameters in x. -/
theorem total_le (hk : 1 ≤ k) (hu : 0 ≤ u) :
    x.total ≤ 11 * k ^ (B.δ - B.decay + 2 * u) := by
  have ha := x.admitted
  have h₀ (v : ℝ) (hv : v ∈ B.rowExponents x.a x.s) :
      k ^ v ≤ k ^ (B.δ - B.decay + 2 * u) :=
    Real.rpow_le_rpow_of_exponent_le hk ((B.row_le ha hv).trans (by linarith))
  have h₁ : k ^ (B.α - 1 + 11 * B.upper + u) ≤ k ^ (B.δ - B.decay + 2 * u) :=
    Real.rpow_le_rpow_of_exponent_le hk
      (add_le_add (B.row_le ha (by simp [Band.rowExponents])) (by linarith))
  have h₂ : k ^ (1 - x.s - 2 * B.lambda₀ + 2 * u) ≤ k ^ (B.δ - B.decay + 2 * u) :=
    Real.rpow_le_rpow_of_exponent_le hk
      (add_le_add (B.row_le ha (by simp [Band.rowExponents])) le_rfl)
  have hc := common_le hk x.height x.positive x.approximation ha x.sheets
  have hi := x.internal_le hk
  have he := arch_le hk ha
  rw [total, localBound_eq B hk]
  linarith only [hc, hi, he, h₁, h₂,
    h₀ (9 * B.upper - 1) (by simp [Band.rowExponents]),
    h₀ (-B.lower) (by simp [Band.rowExponents]),
    h₀ (1 - B.lower / 2 - x.s) (by simp [Band.rowExponents]),
    h₀ (x.a - x.s + 6 * B.upper) (by simp [Band.rowExponents]),
    h₀ (x.a - 1) (by simp [Band.rowExponents]),
    h₀ (-x.s) (by simp [Band.rowExponents])]

end Input

end
end SectionConjecture.LogBound.RowCost
