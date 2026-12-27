import SectionConjecture.LogBound.MarkedWires.CentralBand

/-!
# Room at both ends of the issued shift

The same reach suffices on the displayed band and its preimage. In
particular a page measured on the preimage can use a different cost
threshold from the one needed for the probe on the displayed band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWires.CentralBand

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Availability JointPlan.Centres

local instance : Digit := ⟨2, Nat.prime_two⟩

private theorem room_bounds (b : CentralBand) (w : ℕ) (hw : 2 ≤ w ^ 2)
    (J : Region) (hj : J = b.band w ∨ J = b.preimage w) :
    let L := Real.log ((w ^ 2 : ℕ) : ℝ)
    let m := ⌊b.reach⌋₊
    let N := ⌈2 * b.span + 1⌉₊
    (m : ℝ) * L ≤ -((J.lo : ℝ) * Real.log 2) ∧ (m : ℝ) * L ≤ (J.hi : ℝ) * Real.log 2 ∧
    -((J.lo : ℝ) * Real.log 2) ≤ N * L ∧ (J.hi : ℝ) * Real.log 2 ≤ N * L := by
  intro L m N
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  have pos := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hL
  have inner : b.reach * L ≤ -((J.lo : ℝ) * Real.log 2) ∧
      b.reach * L ≤ (J.hi : ℝ) * Real.log 2 := by
    rcases hj with rfl | rfl
    · simpa only [neg_mul] using b.contains hw
    · simpa only [neg_mul] using b.contains_preimage hw
  have len : (J.hi : ℝ) - J.lo = ((b.band w).hi : ℝ) - (b.band w).lo := by
    rcases hj with rfl | rfl
    · rfl
    · simp only [preimage, Region.shift_hi, Region.shift_lo, Int.cast_add, add_sub_add_right_eq_sub]
  have lo : -(b.span * L) < ((b.band w).lo : ℝ) * Real.log 2 + Real.log 2 :=
    Digit.index_upper _
  have hi : ((b.band w).hi : ℝ) * Real.log 2 ≤ b.span * L := Digit.index_lower _
  have large : (2 * b.span + 1) * L ≤ N * L :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) pos
  have small : (m : ℝ) * L ≤ b.reach * L :=
    mul_le_mul_of_nonneg_right (Nat.floor_le b.reach_nonneg) pos
  have len' := congrArg (fun z : ℝ => z * Real.log 2) len
  have hn := mul_nonneg b.reach_nonneg pos
  exact ⟨small.trans inner.1, small.trans inner.2, by linarith, by linarith⟩

private theorem wide_region (b : CentralBand) (J : ℕ → Region)
    (hj : ∀ w, J w = b.band w ∨ J w = b.preimage w) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (w : ★ℕ) {k : ★ℝ},
      k = ☆((w ^ 2 : ℕ) : ℝ) → Huge k → Wide k ⌊b.reach⌋₊ ☆(J w) := by
  let m := ⌊b.reach⌋₊
  let N := ⌈2 * b.span + 1⌉₊
  eventually M =>
  intro _ _ w k eq hk
  let K : Band := ☆(J w)
  have room : (m : ★ℝ) * sLog k ≤ -digitCost K.lo ∧ (m : ★ℝ) * sLog k ≤ digitCost K.hi ∧
      -digitCost K.lo ≤ N * sLog k ∧ digitCost K.hi ≤ N * sLog k := by
    have large := hk.one_lt
    rw [eq] at large ⊢
    unfold digitCost K Band.lo Band.hi sLog
    rw [‡(Active.Stage.cast_nat m), ‡(Active.Stage.cast_nat N)]
    transfer +merge [large]
    exact room_bounds b w (by exact_mod_cast large) _ (hj _)
  obtain ⟨holds, valid, -⟩ := band_room hk room.1 room.2.1 room.2.2.1 room.2.2.2
  exact ⟨valid, holds⟩

/-- The band is chosen before the grid, with enough room for both costs. -/
theorem wide_both (b : CentralBand) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (w : ★ℕ) {k : ★ℝ},
      k = ☆((w ^ 2 : ℕ) : ℝ) → Huge k →
      ∀ m : ℕ, (m : ℝ) ≤ b.reach →
        Wide k m ☆(b.band w) ∧ Wide k m ☆(b.preimage w) := by
  eventually M =>
  intro _ _ w k eq hk m le
  have hm := Nat.le_floor le
  exact ⟨(‡(wide_region b b.band (fun _ => .inl rfl)) w eq hk).mono hm,
    (‡(wide_region b b.preimage (fun _ => .inr rfl)) w eq hk).mono hm⟩

end SectionConjecture.LogBound.MarkedWires.CentralBand
