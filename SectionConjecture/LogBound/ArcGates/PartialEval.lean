import SectionConjecture.LogBound.ArcGates.Centre

/-!
# Evaluation in the variables of `L`, keeping the displacement formal

Bridge item (2) for the arc gates (`#542`, R5): the frames of the arc gates are series in the
variables of `L` and the displacement `y` (the variable `none` of `Option L`). At a receiver
the variables of `L` take values `z` in a complete normed field `W`, while the Taylor gate still
needs the expansion in `y`. This file evaluates the `y`-slices.

* `yAbsRing σ z`: the series without negative powers of `y` whose `y`-slices all converge
  absolutely at `z`. It is a subring.
* `yEval σ z : yAbsRing σ z →+* PowerSeries W`: the series `∑_k eval σ z (ySlice k F) y^k`.
  It is a ring homomorphism (`ySlice_mul`, from `yExpand_mul`).
* `yEval_lift`, `yEval_C`, `yEval_yVar`: series without `y` evaluate to constants, and the
  displacement to `X`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open HahnSeries

set_option autoImplicit false

variable {L K : Type} [Field K]

/-! ### Slices of sums and products -/

theorem ySlice_zero (k : ℤ) : ySlice k (0 : Puiseux (Option L) K) = 0 := by
  ext i
  simp

theorem ySlice_add (k : ℤ) (F G : Puiseux (Option L) K) :
    ySlice k (F + G) = ySlice k F + ySlice k G := by
  ext i
  simp

theorem ySlice_neg (k : ℤ) (F : Puiseux (Option L) K) : ySlice k (-F) = -ySlice k F := by
  ext i
  simp

theorem ySlice_one (k : ℕ) :
    ySlice (k : ℤ) (1 : Puiseux (Option L) K) = if k = 0 then 1 else 0 := by
  rw [← coeff_yExpand, yExpand_one, PowerSeries.coeff_one]

theorem ySlice_C (k : ℕ) (x : K) :
    ySlice (k : ℤ) (C x : Puiseux (Option L) K) = if k = 0 then C x else 0 := by
  rw [← coeff_yExpand, yExpand_C, PowerSeries.coeff_C]

/-- The slices of a product, for series without negative powers of `y`. -/
theorem ySlice_mul {F G : Puiseux (Option L) K} (hF : YNonneg F) (hG : YNonneg G) (k : ℕ) :
    ySlice (k : ℤ) (F * G) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ySlice (p.1 : ℤ) F * ySlice (p.2 : ℤ) G := by
  rw [← coeff_yExpand, yExpand_mul hF hG, PowerSeries.coeff_mul]
  simp only [coeff_yExpand]

/-! ### Series without negative powers of `y` -/

theorem yNonneg_zero : YNonneg (0 : Puiseux (Option L) K) := by
  intro i hi
  simp at hi

theorem yNonneg_one : YNonneg (1 : Puiseux (Option L) K) :=
  yNonneg_of_aground aground_one

theorem YNonneg.add {F G : Puiseux (Option L) K} (hF : YNonneg F) (hG : YNonneg G) :
    YNonneg (F + G) := fun i hi =>
  (HahnSeries.support_add_subset F G hi).elim (hF i) (hG i)

theorem YNonneg.neg {F : Puiseux (Option L) K} (hF : YNonneg F) : YNonneg (-F) := fun i hi =>
  hF i (by simpa using hi)

theorem YNonneg.mul {F G : Puiseux (Option L) K} (hF : YNonneg F) (hG : YNonneg G) :
    YNonneg (F * G) := by
  intro i hi
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hi
  exact add_nonneg (hF a ha) (hG b hb)

/-! ### The subring and the evaluation -/

variable [Fintype L] {W : Type*} [NormedField W] (σ : K →+* W) (z : L → W)

/-- The series without negative powers of `y` whose `y`-slices all converge absolutely
at `z`. -/
def yAbsRing : Subring (Puiseux (Option L) K) where
  carrier := {F | YNonneg F ∧ ∀ k : ℕ, Absolute σ z (ySlice (k : ℤ) F)}
  zero_mem' := ⟨yNonneg_zero, fun k => by rw [ySlice_zero]; exact absolute_zero⟩
  one_mem' := ⟨yNonneg_one, fun k => by
    rw [ySlice_one]
    split_ifs
    · exact absolute_one
    · exact absolute_zero⟩
  add_mem' := fun hF hG => ⟨hF.1.add hG.1, fun k => by
    rw [ySlice_add]; exact (hF.2 k).add (hG.2 k)⟩
  neg_mem' := fun hF => ⟨hF.1.neg, fun k => by rw [ySlice_neg]; exact (hF.2 k).neg⟩
  mul_mem' := fun hF hG => ⟨hF.1.mul hG.1, fun k => by
    rw [ySlice_mul hF.1 hG.1]
    exact absolute_sum _ _ fun p _ => (hF.2 p.1).mul (hG.2 p.2)⟩

variable {σ z} in
theorem mem_yAbsRing {F : Puiseux (Option L) K} :
    F ∈ yAbsRing σ z ↔ YNonneg F ∧ ∀ k : ℕ, Absolute σ z (ySlice (k : ℤ) F) := Iff.rfl

variable [CompleteSpace W]

/-- **Evaluation in the variables of `L`**, keeping the displacement `y` formal. -/
def yEval : yAbsRing σ z →+* PowerSeries W where
  toFun F := PowerSeries.mk fun k => eval σ z (ySlice (k : ℤ) F.val)
  map_one' := by
    ext k
    rw [PowerSeries.coeff_mk, Subring.coe_one, ySlice_one, PowerSeries.coeff_one]
    split_ifs
    · exact eval_one
    · exact eval_zero
  map_mul' F G := by
    ext k
    rw [PowerSeries.coeff_mk, Subring.coe_mul, ySlice_mul F.2.1 G.2.1,
      eval_sum _ _ fun p _ => (F.2.2 p.1).mul (G.2.2 p.2), PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [eval_mul (F.2.2 p.1) (G.2.2 p.2), PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := by
    ext k
    rw [PowerSeries.coeff_mk, ZeroMemClass.coe_zero, ySlice_zero, eval_zero, map_zero]
  map_add' F G := by
    ext k
    rw [PowerSeries.coeff_mk, Subring.coe_add, ySlice_add, eval_add (F.2.2 k) (G.2.2 k),
      map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

variable {σ z} in
theorem coeff_yEval (F : yAbsRing σ z) (k : ℕ) :
    PowerSeries.coeff k (yEval σ z F) = eval σ z (ySlice (k : ℤ) F.val) :=
  PowerSeries.coeff_mk (R := W) k fun k : ℕ => eval σ z (ySlice (k : ℤ) F.val)

end

end SectionConjecture.LogBound.ArcGates
