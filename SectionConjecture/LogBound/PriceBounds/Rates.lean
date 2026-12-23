import SectionConjecture.LogBound.PriceBounds.Slopes

/-!
# Majorants for individual rows

(23.1), (23.2) and addendum Proposition 44. Only the sampling
and ramp variables need to pay the high digit cost. In particular
it does not occur at the depth of the arc parameter.
-/

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux
open PriceRows RowTests RowCost Scales

variable {k q D T H G F C W : ℝ}

variable {B : Band} {u v S : ℝ} (x : RowCost.Input B k u)

/-- Majorant in the common rows, including the height of b. -/
def height := k ^ (2 * B.τ₁) * x.H + k ^ (6 * B.upper)

/-- Majorant for the offset and for the ordinary variables
on the arc. There is no height of b here. -/
def ordinary (B : Band) (k : ℝ) := k ^ (6 * B.upper)

/-- Additional cost for the digit powers on the complex arc. -/
def ramp (B : Band) (k : ℝ) := k ^ (1 - B.lower / 2)

variable {x}

/-- Both exponents can depend on the individual test. -/
theorem ceiling : x.s ≤ 1 := by
  have h := x.admitted.2.2
  have hp := B.positive
  unfold Band.δ at h
  linarith

/-- The arc power covers constants. -/
theorem ordinary_one (B : Band) (hk : 1 ≤ k) : 1 ≤ ordinary B k := by
  have h := B.gamma.1
  exact Real.one_le_rpow hk (by unfold Band.upper; positivity)

/-- The common exponent also pays for the moving offset. -/
theorem common (x : RowCost.Input B k u) (hk : 1 ≤ k) : Rate k (height x) (base x) := by
  have hx := x.height
  have hh : 1 ≤ height x :=
    (ordinary_one B hk).trans (le_add_of_nonneg_left (by positivity))
  exact Rate.of_slope hk (ceiling (x := x)) hh le_rfl

/-- The arc exponent pays for the ordinary moving offset.
The ramp and arc parameter need their own slope terms. -/
theorem complex (x : RowCost.Input B k u) (hk : 1 ≤ k) :
    Rate k (ordinary B k) (arch B k x.a x.s) := by
  have hp := zero_lt_one.trans_le hk
  apply Rate.of_slope hk (ceiling (x := x)) (ordinary_one B hk)
  exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (k ^ x.a)⁻¹))
    (le_add_of_nonneg_right (by positivity))

/-- Sampling, deep variables and ramps on the common side. -/
theorem commonDepth (hk : 1 ≤ k) (h : Axis G (height x) (k ^ x.s) v S) :
    Accepts G (base x) v S :=
  ⟨_, _, h, le_add_of_nonneg_left (by positivity)⟩

/-- For an arc variable of depth at least a multiple of k^s,
the additional ramp powers may occur in the same variable. -/
theorem rampDepth (hk : 1 ≤ k)
    (h : Axis G (ordinary B k + ramp B k) (k ^ x.s) v S) :
    Accepts G (arch B k x.a x.s) v S := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨_, _, h, ?_⟩
  rw [arch, ordinary, ramp, add_div]
  exact add_le_add_left ((le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) _

/-- The arc parameter only has a polylogarithmic slope. -/
theorem timeDepth (hk : 1 ≤ k) (h : Axis G 1 (k ^ x.a) v S) :
    Accepts G (arch B k x.a x.s) v S := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨_, _, h, ?_⟩
  rw [one_div, arch]
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end
end SectionConjecture.LogBound.PriceBounds
