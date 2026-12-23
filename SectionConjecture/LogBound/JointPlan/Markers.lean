import SectionConjecture.LogBound.RankTests.Test

/-!
# A separate retraction respecting the column weights

Lemma 17.1 (`lem:table`) and [S], the simultaneous
frame criterion. The marker retraction is over the reals and
uses integrality. The active and dormant splittings use their
own complex minors.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice Matrix
open Availability Active

variable [M : World] [Arith M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
  {k : ★ ℝ} {v : E → ℝ} {w : D → ℝ} {f : Matrix E D (★ ℤ)}

/-- For every cutoff the visible ambient coordinates detect
all the input coordinates of at least that weight. -/
def Reflects (w : D → ℝ) (v : E → ℝ) (a : Matrix E D (★ ℝ)) : Prop :=
  ∀ (t : ℝ) (x : D → ★ ℝ), (∀ j, t ≤ v j → (a *ᵥ x) j = 0) →
    ∀ i, t ≤ w i → x i = 0

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
/-- Reflection on an upper interval is injectivity of the corresponding block. -/
private theorem injective_cutoff (hr : Reflects w v (f.map zReal)) (t : ℝ) :
    Function.Injective (Matrix.mulVec <|
      (f.submatrix (fun j : {j // t ≤ v j} => j.val)
        (fun i : {i // t ≤ w i} => i.val)).map zReal) := by
  intro x y he
  let z : D → ★ ℝ := fun i => if h : t ≤ w i then (x - y) ⟨i, h⟩ else 0
  have hz (j : E) (hj : t ≤ v j) : (f.map zReal *ᵥ z) j = 0 := by
    have h := congrFun ((mulVec_sub _ x y).trans (sub_eq_zero.mpr he)) ⟨j, hj⟩
    rw [mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun i => t ≤ w i)]
    have h₁ (i : {i // t ≤ w i}) : z i.val = (x - y) i := dite_eq_left i.property
    have h₂ (i : {i // ¬ t ≤ w i}) : z i.val = 0 := dite_eq_right i.property
    simp only [h₁, h₂, mul_zero, Finset.sum_const_zero, add_zero]
    exact h
  funext i
  have h := hr t z hz i.val i.property
  simpa only [z, dite_eq_left i.property, Subtype.coe_eta, Pi.sub_apply, sub_eq_zero] using h

omit [Fintype D] [DecidableEq E] in
/-- Extend one row of a left inverse at a cutoff by zero on the omitted output
coordinates. Lowering makes this row annihilate the omitted input columns. -/
private theorem extend_inverse_row (hk : Huge k) (hl : Lowers w v (f.map zReal)) (i : D)
    (r : Matrix {a // w i ≤ w a} {b // w i ≤ v b} (★ ℝ))
    (hr : r * (f.submatrix (fun j : {j // w i ≤ v j} => j.val)
      (fun a : {a // w i ≤ w a} => a.val)).map zReal = 1)
    (hc : MaxEntry (Subpower k) r) :
    ∃ row : E → ★ ℝ, (∀ a, (∑ j, row j * f.map zReal j a) = if i = a then 1 else 0) ∧
      (∀ j, Holds (Subpower k) (row j)) ∧ ∀ j, row j ≠ 0 → w i ≤ v j := by
  have : Giant k := ⟨hk⟩
  let row : E → ★ ℝ := fun j => if h : w i ≤ v j then r ⟨i, le_rfl⟩ ⟨j, h⟩ else 0
  refine ⟨row, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : w i ≤ w a
    · have h := Matrix.ext_iff.mpr hr ⟨i, le_rfl⟩ ⟨a, ha⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j => w i ≤ v j)]
      have h₁ (j : {j // w i ≤ v j}) : row j.val = r ⟨i, le_rfl⟩ j := dite_eq_left j.property
      have h₂ (j : {j // ¬ w i ≤ v j}) : row j.val = 0 := dite_eq_right j.property
      simp only [h₁, h₂, zero_mul, Finset.sum_const_zero, add_zero]
      simpa only [Matrix.mul_apply, Matrix.one_apply, Subtype.mk.injEq, Matrix.map_apply,
        Matrix.submatrix_apply] using h
    · rw [ite_eq_right (show i ≠ a from fun h => ha (le_of_eq (congrArg w h)))]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : w i ≤ v j
      · have hz : f.map zReal j a = 0 := by
          by_contra hn
          exact ha (hj.trans (hl j a hn))
        rw [hz, mul_zero]
      · simp [row, hj]
  · intro j
    by_cases hj : w i ≤ v j
    · rw [show row j = r ⟨i, le_rfl⟩ ⟨j, hj⟩ from dite_eq_left hj]
      exact hc _ _
    · rw [show row j = 0 from dite_eq_right hj]
      exact Holds.zero
  · intro j h
    by_contra hn
    exact h (dite_eq_right hn)

omit [DecidableEq E] in
/-- Full column rank gives a subpower left inverse for a subpower integral matrix. -/
private theorem integral_left_inverse (hk : Huge k)
    (hc : MaxEntry (Subpower k) (f.map zReal))
    (hi : Function.Injective (Matrix.mulVec (f.map zReal))) :
    ∃ r : Matrix D E (★ ℝ), r * f.map zReal = 1 ∧ MaxEntry (Subpower k) r := by
  have : Giant k := ⟨hk⟩
  let A := f.map zReal
  let B := Aᵀ * A
  have hd : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective ⇑(Aᵀ * A).mulVecLin
    rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hi
  have he : zReal (fᵀ * f).det = B.det := by
    rw [zReal.map_det]
    change ((fᵀ * f).map zReal).det = B.det
    rw [Matrix.map_mul]
    rfl
  have hne : (fᵀ * f).det ≠ 0 := fun h ↦ hd.ne_zero (by rw [← he, h, map_zero])
  have hdsmall : Holds (Subpower k) B.det⁻¹ := by
    apply Holds.of_le (OneCut.one (p := Subpower k))
    rw [abv_self, abs_inv, ← he]
    exact inv_le_one_of_one_le₀ (Availability.unit_integer hne)
  have hcB : MaxEntry (Subpower k) B := hc.transpose.mul hc
  refine ⟨B⁻¹ * Aᵀ, ?_, (hcB.inv hdsmall).mul hc.transpose⟩
  change B⁻¹ * Aᵀ * A = 1
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul B hd

/-- Lemma 17.1 (`lem:table`), ordinary upper rows, marker part of
the frame criterion. Restrict to weights ≥ w i on both sides for
each row i of the desired inverse. This submatrix has full column
rank by reflection. Its Gram matrix is integral and nonsingular,
so `Availability.unit_integer` and `MaxEntry.inv` control its
inverse. Extend the resulting row by zero and use lowering on
the omitted columns. No bound on the gaps between weights is used. -/
theorem marker_retraction (hk : Huge k)
    (hc : MaxEntry (Subpower k) (f.map zReal)) (hl : Lowers w v (f.map zReal))
    (hr : Reflects w v (f.map zReal)) :
    ∃ r : Matrix D E (★ ℝ), r * f.map zReal = 1 ∧
      MaxEntry (Subpower k) r ∧ Lowers v w r := by
  have hinv (i : D) : ∃ row : E → ★ ℝ,
      (∀ a, (∑ j, row j * f.map zReal j a) = if i = a then 1 else 0) ∧
      (∀ j, Holds (Subpower k) (row j)) ∧ ∀ j, row j ≠ 0 → w i ≤ v j := by
    obtain ⟨r, hr', hc'⟩ := integral_left_inverse
      (f := f.submatrix (fun j : {j // w i ≤ v j} => j.val)
        (fun a : {a // w i ≤ w a} => a.val)) hk
      (fun j a => hc j.val a.val) (injective_cutoff (f := f) hr (w i))
    exact extend_inverse_row (f := f) hk hl i r hr' hc'
  choose r hprod hsmall hlow using hinv
  refine ⟨Matrix.of r, ?_, hsmall, hlow⟩
  ext i a
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact hprod i a

end
end SectionConjecture.LogBound.JointPlan
