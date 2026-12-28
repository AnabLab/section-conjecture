import SectionConjecture.LogBound.JointPlan.Centres.BoundedCorrection
import SectionConjecture.LogBound.JointPlan.Centres.FlagCosts

/-!
# Uniform active allowance for the polynomial correction

TrRank 185–202, 329–335. The conversion, ordinary minor bound and
register sizes occur with fixed powers. Charge each sum and product
at the same arithmetic scale before choosing the lift or its exponent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups MarkedWires

theorem register_card_le_list (S : Shape) :
    Fintype.card S.equations.α ≤ Fintype.card (ListIndex S) ∧
    Fintype.card S.inputs.α ≤ Fintype.card (ListIndex S) ∧
    Fintype.card S.output.α ≤ Fintype.card (ListIndex S) := by
  refine ⟨Fintype.card_le_of_injective (fun i => (.inl (.inr i) : ListIndex S)) ?_,
    Fintype.card_le_of_injective (fun i => (.inr (.inr (.inl i)) : ListIndex S)) ?_,
    Fintype.card_le_of_injective (fun i => (.inr (.inr (.inr (.inr i))) : ListIndex S)) ?_⟩
  · exact fun _ _ e => Sum.inr.inj (Sum.inl.inj e)
  · exact fun _ _ e => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e))
  · exact fun _ _ e => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))

namespace CorrectionAllowance

private structure Bound (X a C : ℝ) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ Real.exp (C * X)

variable {a b C D X : ℝ}

private theorem Bound.mul (ha : Bound X a C) (hb : Bound X b D) :
    Bound X (a * b) (C + D) := by
  refine ⟨mul_nonneg ha.nonneg hb.nonneg, ?_⟩
  rw [add_mul, Real.exp_add]
  exact mul_le_mul ha.le hb.le hb.nonneg (Real.exp_pos _).le

private theorem Bound.add (ha : Bound X a C) (hb : Bound X b D) (hx : 1 ≤ X) :
    Bound X (a + b) (max C D + 1) := by
  refine ⟨add_nonneg ha.nonneg hb.nonneg, ?_⟩
  have hx₀ := zero_le_one.trans hx
  have h₂ : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  rw [add_mul, one_mul, Real.exp_add]
  calc
    _ ≤ Real.exp (max C D * X) + Real.exp (max C D * X) :=
      add_le_add (ha.le.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx₀)))
        (hb.le.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx₀)))
    _ = Real.exp (max C D * X) * 2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le

private theorem Bound.pow (ha : Bound X a C) (n : ℕ) :
    Bound X (a ^ n) ((n : ℝ) * C) := by
  refine ⟨pow_nonneg ha.nonneg _, ?_⟩
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ ha.nonneg ha.le _

/-- A sum costs one more than the larger exponent constant, a product
costs the sum. The register and conversion constants are independent. -/
def constant (d R : ℕ) (size C : ℝ) : ℝ :=
  let plus := fun x y : ℝ => max x y + 1
  let r := ((R - 1 : ℕ) : ℝ)
  let input := C + plus (r * (plus size 0 + plus 0 1)) (r * (1 + C))
  let effect := plus (plus (size + 1) 0) (size + input)
  let sectionCost := size + r * (size + plus 0 C) + C
  let copy := C + (d : ℝ) * (plus size 0 + plus 1 1)
  plus 0 (sectionCost + plus (size + (C + effect)) copy)

set_option maxHeartbeats 400000 in
/-- Evaluate the actual correction price. The conclusion includes the
identity term of the shear, in both directions. -/
theorem price (S : Shape) (d R : ℕ) {size B K : ℝ} (hx : 1 ≤ X)
    (hN : (Fintype.card (ListIndex S) : ℝ) ≤ Real.exp (size * X))
    (hB₀ : 0 ≤ B) (hB : B ≤ Real.exp (C * X)) (hK₀ : 0 ≤ K) (hK : K ≤ Real.exp X) :
    1 ≤ 1 + polynomialCorrectionPrice S d R B K ∧
    1 + polynomialCorrectionPrice S d R B K ≤ Real.exp (constant d R size C * X) := by
  have card {m : ℕ} (hm : m ≤ Fintype.card (ListIndex S)) : Bound X (m : ℝ) size :=
    ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hm).trans hN⟩
  obtain ⟨hI, hX, hO⟩ := register_card_le_list S
  have eqs := card hI
  have inputs := card hX
  have outputs := card hO
  have one : Bound X 1 0 := ⟨zero_le_one, by simp⟩
  have two : Bound X 2 1 := ⟨by norm_num, by rw [one_mul]; linarith [Real.add_one_le_exp X]⟩
  have conv : Bound X B C := ⟨hB₀, hB⟩
  have minor : Bound X K 1 := ⟨hK₀, by rwa [one_mul]⟩
  have point := ((inputs.add one hx).mul (one.add minor hx)).pow (R - 1)
  have time := (two.mul conv).pow (R - 1)
  have input := conv.mul (point.add time hx)
  have effect := ((eqs.mul minor).add one hx).add (inputs.mul input) hx
  have sectionCost := (outputs.mul ((outputs.mul (one.add conv hx)).pow (R - 1))).mul conv
  have copy := conv.mul (((outputs.add one hx).mul (two.add minor hx)).pow d)
  have cost := sectionCost.mul ((outputs.mul (conv.mul effect)).add copy hx)
  exact ⟨le_add_of_nonneg_right cost.nonneg, (one.add cost hx).le⟩

/-- Pay a power at the same retained exponent used for the active matrix. -/
theorem power {k : ℕ} {s : ℝ} (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) (n : ℕ) :
    (k : ℝ) ^ n ≤ Real.exp ((2 * (n : ℝ)) * (k : ℝ) ^ s) := by
  simpa only [zero_mul, Real.exp_zero, mul_one, zero_add] using
    FlagMatrix.pay_power (C := 0) hk hs n

/-- A common constant for the conversion and the transported basis.
Here p bounds the list size by k^p and D pays for the split basis. -/
def frameConstant (d R p : ℕ) (C D : ℝ) : ℝ :=
  max C (constant d R (2 * (p : ℝ)) C + D + 2 * (p : ℝ))

variable {Bd : Scales.Band} {s B T : ℝ} {k p : ℕ}

local notation "rate" => (k : ℝ) ^ s
local notation "ordinary" => Real.exp ((k : ℝ) ^ (Bd.α + 10 * Bd.upper))

set_option maxHeartbeats 400000 in
/-- This is the precise product in the simultaneous transport lemma.
For a polynomial split basis use `power hk hs n` for the last argument. -/
theorem at_scale (S : Shape) (d R : ℕ) (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (height : Bd.α + 10 * Bd.upper ≤ s) (hN : Fintype.card (ListIndex S) ≤ k ^ p)
    (hB₀ : 0 ≤ B) (hB : B ≤ Real.exp (C * rate)) (hT : T ≤ Real.exp (D * rate)) :
    B ≤ Real.exp (frameConstant d R p C D * rate) ∧
    1 ≤ 1 + polynomialCorrectionPrice S d R B ordinary ∧
    Fintype.card (ListIndex S) * ((1 + polynomialCorrectionPrice S d R B ordinary) * T) ≤
      Real.exp (frameConstant d R p C D * rate) := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hx : 1 ≤ rate := Real.one_le_rpow hk₁ (by linarith)
  have hx₀ := zero_le_one.trans hx
  have hsize : (Fintype.card (ListIndex S) : ℝ) ≤ (k : ℝ) ^ p := by exact_mod_cast hN
  have hK : ordinary ≤ Real.exp rate :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hk₁ height)
  obtain ⟨hone, hc⟩ := price S d R hx (hsize.trans (power hk hs p))
    hB₀ hB (Real.exp_pos _).le hK
  refine ⟨hB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left _ _) hx₀)), hone, ?_⟩
  have hprod := (mul_le_mul_of_nonneg_left hT (zero_le_one.trans hone)).trans
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  rw [← Real.exp_add, ← add_mul] at hprod
  refine (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (Fintype.card (ListIndex S)))).trans ?_
  exact (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le).trans
    ((FlagMatrix.pay_power hk hs p).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx₀)))

end CorrectionAllowance
end SectionConjecture.LogBound.JointPlan.Centres
