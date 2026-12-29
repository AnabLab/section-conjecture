import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.ScalarCopy.Depth

/-!
# A common band for the two central wire families

Trperiod 1160–1210 and 1243–1251, trmark 7–45, Proof-Bands §§5–6.
The raw labels are square roots of the arithmetic sizes. Use one band
with room for both the original moving wires and their common shift.
Its width is fixed before choosing the measurement parameters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWires

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Filter Topology Availability.OrientationData

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- A bound on every additional cut in log units, the grid radius
for markers and flags, and the moving shift (m₀ − R). -/
structure CentralBand where
  radius : ℕ
  extra : ℝ
  twist : ℝ

namespace CentralBand

variable (b : CentralBand)

/-- The additional requests include the preimage requirements on
the original moving bands. -/
def reach : ℝ := margin b.radius + |b.extra|

/-- Allow a digit for rounding each of the endpoint and the twist. -/
def span : ℝ := b.reach + |b.twist| + 2

/-- Width in natural logarithmic units, for both register formats. -/
def width : ℝ := 2 * b.span + 1

theorem reach_nonneg : 0 ≤ b.reach := by unfold reach; positivity

theorem span_pos : 0 < b.span := by
  have := b.reach_nonneg
  unfold span
  positivity

theorem width_pos : 0 < b.width := by
  have := b.span_pos
  unfold width
  positivity

private theorem log_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp
  exact Real.log_nonneg (by exact_mod_cast h)

/-- The unshifted endpoints on an arithmetic size. The same formula
also gives an empty band at zero or one. -/
def cuts (n : ℕ) : Region where
  lo := Digit.index (-(b.span * Real.log (n : ℝ)))
  hi := Digit.index (b.span * Real.log (n : ℝ))
  le := Digit.index_mono (neg_le_self (mul_nonneg b.span_pos.le (log_nonneg n)))

/-- Band on all the original integer labels. -/
def band (w : ℕ) : Region := b.cuts (w ^ 2)

/-- The one digit shift shared by every moving column. -/
def move (n : ℕ) : ℤ := Digit.index (b.twist * Real.log (n : ℝ))

/-- Prepare the moving assignment on this band before the Tate shift. -/
def preimage (w : ℕ) : Region := (b.band w).shift (-b.move (w ^ 2))

/-- The shift restores the displayed band exactly, including the rounding. -/
@[simp] theorem shift_preimage (w : ℕ) :
    (b.preimage w).shift (b.move (w ^ 2)) = b.band w := by
  ext <;> simp [preimage]

/-- Relabelling leaves the binary width unchanged at every index. -/
@[simp] theorem len_preimage (w : ℕ) : (b.preimage w).len = (b.band w).len :=
  Region.len_shift _ _

private theorem cut_bounds (n : ℕ) :
    let L := Real.log (n : ℝ)
    b.span * L ≤ -((b.cuts n).lo : ℝ) * Real.log 2 ∧
    -((b.cuts n).lo : ℝ) * Real.log 2 ≤ b.span * L + Real.log 2 ∧
    b.span * L - Real.log 2 ≤ ((b.cuts n).hi : ℝ) * Real.log 2 ∧
    ((b.cuts n).hi : ℝ) * Real.log 2 ≤ b.span * L := by
  let x := b.span * Real.log (n : ℝ)
  have hl : (Digit.index (-x) : ℝ) * Real.log 2 ≤ -x := Digit.index_lower _
  have hl' : -x < (Digit.index (-x) : ℝ) * Real.log 2 + Real.log 2 := Digit.index_upper _
  have hh : x < (Digit.index x : ℝ) * Real.log 2 + Real.log 2 := Digit.index_upper _
  refine ⟨?_, ?_, sub_le_iff_le_add.mpr hh.le, Digit.index_lower _⟩
  · rw [neg_mul]
    exact le_neg.mpr hl
  · rw [neg_mul]
    change -((Digit.index (-x) : ℝ) * Real.log 2) ≤ x + Real.log 2
    linarith

/-- At either end one may spend the absolute twist in addition
to the prescribed margin. -/
private theorem inner {n : ℕ} (hn : 2 ≤ n) :
    let L := Real.log (n : ℝ)
    let m := |(b.move n : ℝ) * Real.log 2|
    b.reach * L + m ≤ -((b.cuts n).lo : ℝ) * Real.log 2 ∧
    b.reach * L + m ≤ ((b.cuts n).hi : ℝ) * Real.log 2 := by
  let L := Real.log (n : ℝ)
  have hl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hL : 0 ≤ L := log_nonneg n
  have h₀ : (b.move n : ℝ) * Real.log 2 ≤ b.twist * L := Digit.index_lower _
  have h₁ : b.twist * L < (b.move n : ℝ) * Real.log 2 + Real.log 2 := Digit.index_upper _
  have hm : |(b.move n : ℝ) * Real.log 2| ≤ |b.twist| * L + Real.log 2 := by
    rw [← abs_of_nonneg hL, ← abs_mul]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (b.twist * L)],
      by linarith [le_abs_self (b.twist * L), Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩
  obtain ⟨ha, _, hb, _⟩ := b.cut_bounds n
  dsimp only [span] at ha hb
  constructor <;> linarith

/-- The required central interval lies in the final band. -/
theorem contains {w : ℕ} (hw : 2 ≤ w ^ 2) :
    let L := Real.log ((w ^ 2 : ℕ) : ℝ)
    b.reach * L ≤ -((b.band w).lo : ℝ) * Real.log 2 ∧
    b.reach * L ≤ ((b.band w).hi : ℝ) * Real.log 2 := by
  obtain ⟨ha, hb⟩ := b.inner hw
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ha,
    (le_add_of_nonneg_right (abs_nonneg _)).trans hb⟩

/-- The same interval lies in the actual preimage band. -/
theorem contains_preimage {w : ℕ} (hw : 2 ≤ w ^ 2) :
    let L := Real.log ((w ^ 2 : ℕ) : ℝ)
    b.reach * L ≤ -((b.preimage w).lo : ℝ) * Real.log 2 ∧
    b.reach * L ≤ ((b.preimage w).hi : ℝ) * Real.log 2 := by
  obtain ⟨ha, hb⟩ := b.inner hw
  simp only [preimage, band, Region.shift_lo, Region.shift_hi, Int.cast_add, Int.cast_neg]
  constructor
  · linarith [neg_le_abs ((b.move (w ^ 2) : ℝ) * Real.log 2)]
  · linarith [le_abs_self ((b.move (w ^ 2) : ℝ) * Real.log 2)]

variable {w u : ℕ → ℕ} {l : Filter ℕ}

/-- The format bound sees the arithmetic size even though the raw
wire family is indexed by its square root. -/
theorem fits (hu : Tendsto u l atTop) (hs : ∀ᶠ i in l, u i = w i ^ 2) :
    ScalarCopy.Fits (b.band ∘ w) u l b.width := by
  apply ScalarCopy.Fits.of_cuts hu 0
  filter_upwards [hs] with i hi
  rw [hi]
  refine ⟨_, _, rfl, rfl, ?_⟩
  unfold width
  linarith [log_nonneg (w i ^ 2)]

/-- In particular the moving assignment can be prepared with the
same width budget, even when the twist has negative sign. -/
theorem fits_preimage (hu : Tendsto u l atTop) (hs : ∀ᶠ i in l, u i = w i ^ 2) :
    ScalarCopy.Fits (b.preimage ∘ w) u l b.width :=
  (b.fits hu hs).shift fun i => -b.move (w i ^ 2)

/-- One radius controls both endpoint margins and growth. -/
theorem room {Z : Shape} {h d : ℕ} {a : Family Z h d} (ha : a.band = b.band)
    (hu : Tendsto u l atTop) (hs : ∀ᶠ i in l, u i = w i ^ 2) :
    a.Room w u b.radius l := by
  refine ⟨b.span + 1, ?_⟩
  filter_upwards [hs, hu.eventually (eventually_ge_atTop 2)] with i hi hn
  rw [hi] at hn
  rw [hi, ha]
  have hm : (margin b.radius : ℝ) ≤ b.reach := le_add_of_nonneg_right (abs_nonneg _)
  have h := mul_le_mul_of_nonneg_right hm (log_nonneg (w i ^ 2))
  obtain ⟨h₁, h₂⟩ := b.contains hn
  refine ⟨h.trans h₁, h.trans h₂, ?_⟩
  obtain ⟨_, hl, _, hr⟩ := b.cut_bounds (w i ^ 2)
  have hx : Real.log 2 ≤ Real.log ((w i ^ 2 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  unfold band
  constructor <;> linarith [log_nonneg (w i ^ 2)]

end CentralBand
end
end SectionConjecture.LogBound.MarkedWires
