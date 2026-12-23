import SectionConjecture.LogBound.GridProfiles.Marked

/-!
# The actual margin used in the induction

[A, Corollary G.11, lines 13379–13390]. Six additional
units on each side of a macroscopic band suffice to absorb
the enlarged band of the transversality estimate.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

variable {P : PairGauge} {K : LogScale B.U} {N : ℕ} {s : ℕ → ℝ}
  {W : Square B t} {x y : ℤ × ℤ}
  {J : α → Region} {l u : ℝ}

omit [B.VanishingBatch] in
/-- The five-unit margin, including the upward rounding in
the actual definition of enlargement. -/
theorem margin (ht : B.Trace K) :
    B.AtDigit (fun i => (Grid.margin (K.height i) : ℤ)) 5 := by
  have e : (fun i => (Grid.margin (K.height i) : ℤ)) = fun i => -(Digit.place K (-5) i) := by
    funext i
    unfold Grid.margin Digit.place Digit.index
    rw [neg_mul, neg_div, Int.floor_neg, neg_neg]
    apply Int.natCast_ceil_eq_ceil
    exact div_nonneg (mul_nonneg (by norm_num) (ht.log_pos i).le) Digit.log_base_pos.le
  rw [e]
  have h := ht.place_at (-5)
  unfold LimitStates.Scale.AtDigit at *
  simpa only [Int.cast_neg, neg_mul, mul_neg, neg_neg] using h.neg

omit [B.VanishingBatch] in
/-- Rounding in the original band leaves a strict unit of
slack at each endpoint before the next induction step. -/
theorem inside (ht : B.Trace K) {R : ℝ} (hR : 0 ≤ R) (h : B.Box J l u)
    (lo : l ≤ -(R + 6)) (hi : R + 6 ≤ u) :
    Grid.enlarged K (Region.macro K (-R) R) ≤ᶠ[B.U] J := by
  have H := ht.macro_box (show -R ≤ R from neg_le_self hR)
  have I : B.Box (Grid.enlarged K (Region.macro K (-R) R)) (-R - 5) (R + 5) :=
    ⟨H.lo.sub (margin ht), H.hi.add (margin ht)⟩
  exact I.eventually_le h (by linarith) (by linarith)

end
end SectionConjecture.LogBound.GridProfiles
