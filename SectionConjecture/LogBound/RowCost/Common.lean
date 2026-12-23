import SectionConjecture.LogBound.Flags.Schedule

/-!
# The conditioning and height factors in the common rows

Equation (23.1) (`eq:rb5`), Proposition 12.1 (`eq:dens5`) and
addendum `prop:234`. Use (11.1) on the height and the reciprocal
density together. The factor in the number of attainable records
is paid only once.
-/

namespace SectionConjecture.LogBound.RowCost

noncomputable section

open Filter Topology Scales Flags

variable {B : Band} {k a s H ρ e u : ℝ}

/-- A normalized bound at an admissible pair of exponents. Here
H bounds 1 + h_b + log k and e is the exponent of the number
of records, including its subpower loss. -/
def common (B : Band) (k a s H ρ e : ℝ) : ℝ :=
  k ^ (e + a) / ρ * (k⁻¹ + (k ^ (2 * B.τ₁) * H + k ^ (6 * B.upper)) / k ^ s)

/-- Use (11.1) also on the terms without an explicit height factor. -/
theorem separate (hk : 1 ≤ k) (hH : 1 ≤ H) (hp : 0 < ρ) (hh : H / ρ ≤ k ^ B.α) :
    common B k a s H ρ e ≤
      k ^ (e + a + B.α) * (k⁻¹ + k ^ (2 * B.τ₁ - s) + k ^ (6 * B.upper - s)) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  have h' : 0 < H := zero_lt_one.trans_le hH
  have h₀ : 1 / ρ ≤ k ^ B.α := (div_le_div_of_nonneg_right hH hp.le).trans hh
  rw [Real.rpow_add h, Real.rpow_sub h, Real.rpow_sub h]
  calc
    _ = k ^ (e + a) * (k⁻¹ * (1 / ρ) + k ^ (2 * B.τ₁) / k ^ s * (H / ρ)
        + k ^ (6 * B.upper) / k ^ s * (1 / ρ)) := by unfold common; ring
    _ ≤ k ^ (e + a) * (k⁻¹ * k ^ B.α + k ^ (2 * B.τ₁) / k ^ s * k ^ B.α
        + k ^ (6 * B.upper) / k ^ s * k ^ B.α) := by
      gcongr
    _ = _ := by ring

/-- Each summand before conditioning has the necessary margin
for every admitted s, including the smallest s. -/
theorem margins (ha : B.admits a s) (he : e ≤ B.upper + u) :
    let r := B.α - 1 + 11 * B.upper + u
    e + a + B.α + (-1) ≤ r ∧ e + a + B.α + (2 * B.τ₁ - s) ≤ r ∧
      e + a + B.α + (6 * B.upper - s) ≤ r := by
  have hd := (B.admitted_common ha).depth
  have hu := ha.1.2
  have hg : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
  simp only [Band.τ₁, Band.lower]
  constructor
  · linarith
  constructor <;> linarith

/-- Common comparison, including the marked lift probability and
the factor k^a in the receiver law. The constant is uniform in
both exponents and in the loss u. -/
theorem common_le (hk : 1 ≤ k) (hH : 1 ≤ H) (hp : 0 < ρ) (hh : H / ρ ≤ k ^ B.α)
    (ha : B.admits a s) (he : e ≤ B.upper + u) :
    common B k a s H ρ e ≤ 3 * k ^ (B.α - 1 + 11 * B.upper + u) := by
  have h : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨h₁, h₂, h₃⟩ := margins ha he
  refine (separate hk hH hp hh).trans ?_
  rw [mul_add, mul_add, ← Real.rpow_neg_one, ← Real.rpow_add h,
    ← Real.rpow_add h, ← Real.rpow_add h]
  linarith only [Real.rpow_le_rpow_of_exponent_le hk h₁,
    Real.rpow_le_rpow_of_exponent_le hk h₂, Real.rpow_le_rpow_of_exponent_le hk h₃]

end
end SectionConjecture.LogBound.RowCost
