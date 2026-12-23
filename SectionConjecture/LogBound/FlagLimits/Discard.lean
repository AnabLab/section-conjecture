import SectionConjecture.LogBound.FlagMetric.Bounds

/-!
# Both parts of the graded distance

Lemma 15.2 (`lem:source`). Keep the residual of each piece, so
that the average is of the actual squared distances throughout.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open Arena

attribute [local instance] Arena.Facts.holds

/-- The contribution omitted in the upper bound of Lemma 15.2 is
the kernel's nonnegative squared distance to cold. -/
theorem graded {a : Arena} {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    (e : X ≃ Q × K) (l : ℝ) (x : a X) (q : a Q) :
    gain l x (attach e l q) + dist (gradeK e x) (a.anchor K l) ^ 2 ≤ gain l (gradeQ e x) q := by
  have h := dist_grade e x (attach e l q)
  rw [attach, gradeQ_pack, gradeK_pack] at h
  rw [gain, gain, cold_attach, attach]
  linarith only [h]

/-- Version of nonexpansive grading retaining both coordinates. -/
class Discard (M : World) [Arith M] : Prop where
  both {a : ★ Arena} {A B C : Wire} (t : Temp) (e : Chart A B C)
      (x : B.Register a) (q : A.Register a) :
    score t x (append t e q) + rd (e.right x) (cold a t C) ^ 2 ≤ score t (e.left x) q

/-- Transfer of both squared terms. -/
theorem Discard.event : ∀ᵂ M, Discard M := by
  eventually M =>
  refine ⟨?_⟩
  unfold score
  transfer
  intro a A B C t e x q
  exact graded e t.l x q

open ValuedLattice

namespace Chain

variable [M : World] [Arith M] [Rules M] [DistanceKit M]
  {a : ★ Arena} {A B C : Wire} {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t}
  {x : B.Register a} {X : b.Obj B} {s : ℝ}

/-- The residual on each graded piece. Index zero accounts for
the cold complement of the first restriction. -/
def lost (t : Temp) (ρ : ★ ℝ) : {B : Wire} → Chain B → B.Register a → ℕ → ★ ℝ
  | _, .stop B, x, 0 => zoom (area t ρ) (rd x (cold a t B) ^ 2)
  | _, .stop _, _, _+1 => 0
  | _, .step (C := C) _ _ _ e _ _, x, 0 =>
    zoom (area t ρ) (rd (e.right x) (cold a t C) ^ 2)
  | _, .step _ _ _ e _ f, x, j+1 => f.lost t ρ (e.left x) j

omit [Rules M] [DistanceKit M] in
/-- Residuals are nonnegative, including empty and repeated levels. -/
theorem lost_nonneg (f : Chain B) (ht : t.Good) (hρ : 0 ≤ ρ) (x : B.Register a) (j : ℕ) :
    0 ≤ f.lost t ρ x j := by
  have ha : 0 ≤ area t ρ := mul_nonneg ht.width_pos.le (mul_nonneg ht.width_pos.le hρ)
  induction f generalizing j with
  | stop => cases j with
    | zero => exact zoom_nonneg ha (sq_nonneg _)
    | succ => exact le_rfl
  | step i p hi e he g ih => cases j with
    | zero => exact zoom_nonneg ha (sq_nonneg _)
    | succ => exact ih _ _

/-- The whole grading inequality in Lemma 15.2, with every
residual measured at cold. -/
theorem with_loss [Discard M] (f : Chain B) (hx : b.Rep x X) (s : ℝ) :
    value ρ t x (f.ray a t (tick t s)) +
      (∑ j ∈ Finset.range (f.count+1), f.lost t ρ x j) ≤ 2 * realEmbed s * f.total X := by
  induction f with
  | stop =>
    simp only [ray, count, zero_add, Finset.sum_range_one, lost, total,
      value, score, DistanceKit.rd_self, zero_pow (by decide : 2 ≠ 0), zero_sub,
      map_neg, neg_add_cancel, mul_zero, le_refl]
  | @step A B C i p hi e he g ih =>
    have ha : 0 ≤ area t ρ := mul_nonneg b.good.width_pos.le (b.good.huge b.huge).nonneg
    have h := zoom_mono ha (Discard.both t e x ((g.ray a t (tick t s)).shift (tick t s)))
    rw [map_add] at h
    have m := hx.left he
    change value _ _ _ _ + _ ≤ value _ _ _ _ at h
    rw [value_full m] at h
    rw [ray, count, Finset.sum_range_succ', total, mul_add]
    simp only [lost]
    linarith only [h, ih m]

end Chain

end
end SectionConjecture.LogBound.FlagMetric
