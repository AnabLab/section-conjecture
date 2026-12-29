import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreBranches
import Mathlib.Tactic.FinCases
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreRecovery
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Legendre comparison branch for the square lattice

The transformation law at the fixed point of S forces E₆ to vanish.
In the normalization of the period recovery theorem this gives j(i) = 1728.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence IteratedPeriods.Legendre
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic (j)
open Matrix UpperHalfPlane ModularGroup ModularForm
open scoped MatrixGroups

private theorem E₆_at_I : E₆ I = 0 := by
  have fixed : S • I = I := by
    rw [modular_S_smul, UpperHalfPlane.ext_iff]
    norm_num
  have power : Complex.I ^ (6 : ℤ) = -1 := by
    rw [show (6 : ℤ) = ((2 : ℕ) : ℤ) * 3 by norm_num, _root_.zpow_mul,
      zpow_natCast, Complex.I_sq]
    norm_num
  have h := SlashInvariantForm.slash_action_eqn'' E₆
    (show (S : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨S, rfl⟩) I
  change E₆ (S • I) = denom S I ^ (6 : ℤ) * E₆ I at h
  rw [fixed, denom_S, coe_I, power] at h
  linear_combination h / 2

/-- The smooth Legendre parameter -1 admits the period ratio i. -/
theorem cm_j : jInvariant (-1 : ℂ) = j UpperHalfPlane.I := by
  have h : jInvariant (-1 : ℂ) = 1728 := by norm_num [jInvariant]
  rw [h, j, eq_div_iff (discriminant_ne_zero _), discriminant_eq_E₄_cube_sub_E₆_sq, E₆_at_I]
  ring

/-- Use the same comparison branch for both entries of the period ratio. -/
theorem cm_branch : ∃ B : ComparisonBranch, (-1 : ℂ) ∈ B.dom ∧
    (B.comparisonMatrix (-1))⁻¹ 1 0 = Complex.I * (B.comparisonMatrix (-1))⁻¹ 0 0 :=
  periodRecovery.cover (z := -1) (by norm_num [IsSmoothParameter]) UpperHalfPlane.I cm_j

end SectionConjecture.LogBound.LegendreBlock

noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Matrix

local notation "ι" => algebraMap ℚ ℂ

/-- The holomorphic period column has eigenvalue i. This fixes the
sign of the rational endomorphism after a change of marking. -/
def CMAt (P : Sq) (J : Square ℚ) : Prop :=
  J.map ι *ᵥ (fun i => P i 0) = Complex.I • (fun i => P i 0)

private lemma at_ratio (P : GL Ix ℂ) (m : GL Ix ℚ)
    (ratio : (m.val.map ι * P.val) 1 0 = Complex.I * (m.val.map ι * P.val) 0 0) :
    ∃ J : Square ℚ, J ^ 2 = -1 ∧ CMAt P.val J := by
  let R : Square ℚ := !![0, 1; -1, 0]
  have sq : R * R = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]
  let J := m.inv * R * m.val
  have left : m.val * J = R * m.val := by
    unfold J
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, m.val_inv, one_mul]
  refine ⟨J, ?_, ?_⟩
  · apply (Units.mul_right_inj m).mp
    rw [pow_two, ← Matrix.mul_assoc, left, Matrix.mul_assoc, left,
      ← Matrix.mul_assoc, sq, neg_mul, one_mul, mul_neg, mul_one]
  · have comm : m.val.map ι * J.map ι = R.map ι * m.val.map ι := by
      simpa only [Matrix.map_mul] using congrArg (fun x : Square ℚ => x.map ι) left
    let w : Ix → ℂ := fun i => P.val i 0
    have rel : (m.val.map ι *ᵥ w) 1 = Complex.I * (m.val.map ι *ᵥ w) 0 := ratio
    have eigen : R.map ι *ᵥ (m.val.map ι *ᵥ w) = Complex.I • (m.val.map ι *ᵥ w) := by
      generalize m.val.map ι *ᵥ w = v at rel ⊢
      funext i
      fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        rel, ← mul_assoc, Complex.I_mul_I]
    apply Matrix.mulVec_injective_of_isUnit _ ((GeneralLinearGroup.map ι m).isUnit)
    change m.val.map ι *ᵥ (J.map ι *ᵥ w) = m.val.map ι *ᵥ (Complex.I • w)
    rw [mulVec_mulVec, comm, ← mulVec_mulVec, mulVec_smul, eigen]

/-- The first de Rham basis vector is the holomorphic form.
Consequently the action is upper triangular in this very frame. -/
theorem CMAt.comparison {P : GL Ix ℂ} {J : Square ℚ} (h : CMAt P.val J) :
    ∃ D : Sq, J.map ι * P.val = P.val * D ∧ D 1 0 = 0 ∧ D 0 0 = Complex.I := by
  let D := P.inv * (J.map ι * P.val)
  have eq : J.map ι * P.val = P.val * D := by
    unfold D
    rw [← Matrix.mul_assoc, P.val_inv, one_mul]
  have col : (fun i => D i 0) = Complex.I • Pi.single (0 : Ix) (1 : ℂ) := by
    apply Matrix.mulVec_injective_of_isUnit _ P.isUnit
    change (fun i => (P.val * D) i 0) = _
    rw [← eq, mulVec_smul, mulVec_single_one]
    exact h
  exact ⟨D, eq, by simpa using congrFun col 1, by simpa using congrFun col 0⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {X : Panel 2 (line E).H Ix} {V : Coeff (line E).H Ix}

/-- At the auxiliary section of the square cover the Legendre parameter
is −1. Select the period ratio i, then undo the rational marking change
provided by the same comparison torsor as the calibrated frame. -/
theorem exists_cmAt (br : BettiBranches X) (s : (line E).H.Mark)
    (point : coord s ^ 2 = -1) :
    ∃ J : Square ℚ, J ^ 2 = -1 ∧ CMAt (X.P s).val J := by
  obtain ⟨B, b, e⟩ := br s
  have orig := B.comparison _ b
  have cmp := e.self_of_nhds
  rw [point] at orig cmp
  obtain ⟨C, c, ratio⟩ := cm_branch
  obtain ⟨m, hm⟩ := IteratedPeriods.Legendre.periodRecovery.markings.pointwise.transitive
    (C.comparison _ c) orig
  have inv : (C.comparisonMatrix (-1))⁻¹ = m.val.map ι * (X.P s).val := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc]
    change (C.comparisonMatrix (-1) * IteratedPeriods.Legendre.markingChangeMatrix m) *
        (X.P s).val = 1
    rw [← hm, ← cmp, Units.inv_mul]
  rw [inv] at ratio
  exact at_ratio (X.P s) m ratio

/-- Obtain the two actions at the specified mark of the actual
coefficient. This uses only the comparison with the Betti realization. -/
theorem cm_on_coefficient (br : BettiBranches X) (period : V.P = X.P)
    (s : (line E).H.Mark) (point : coord s ^ 2 = -1) :
    ∃ (J : Square ℚ) (D : Sq), J ^ 2 = -1 ∧ CMAt (V.P s).val J ∧
      J.map ι * (V.P s).val = (V.P s).val * D ∧ D 1 0 = 0 ∧ D 0 0 = Complex.I := by
  rw [period]
  obtain ⟨J, sq, hJ⟩ := exists_cmAt br s point
  obtain ⟨D, hD⟩ := hJ.comparison (P := X.P s)
  exact ⟨J, D, sq, hJ, hD⟩

end SectionConjecture.LogBound.LegendreBlock
end
