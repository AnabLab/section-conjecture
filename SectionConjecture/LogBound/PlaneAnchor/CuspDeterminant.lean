import Mathlib.LinearAlgebra.Matrix.Adjugate
import SectionConjecture.LogBound.PlaneAnchor.CuspCharacter

/-!
# The arithmetic determinant at the normalized Legendre cusp

For the auxiliary coefficient of fxstart 21–31, the normalization at
the unit-one ray fixes a vector in the kernel of the residue. This
determines the determinant on every lift from the face. The original
arithmetic coefficient may still carry a nontrivial kernel character.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre
open scoped Topology unitInterval

local notation "ψ" => algebraMap ℚ ℚ_[2]

section Binary

variable {K : Type} [Field K] {A N : Matrix (Fin 2) (Fin 2) K} {w : Fin 2 → K}

/-- Rows annihilating the same nonzero vector have zero exterior product. -/
private lemma common_kernel_adjugate (hw : w ≠ 0) (ha : A *ᵥ w = 0)
    (hn : N *ᵥ w = 0) : A * adjugate N = 0 := by
  have wedge (i j : Fin 2) : A i 0 * N j 1 - A i 1 * N j 0 = 0 := by
    have u := congrFun ha i
    have v := congrFun hn j
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at u v
    by_cases h : w 0 = 0
    · have h' : w 1 ≠ 0 := fun e => hw (by funext l; fin_cases l; exact h; exact e)
      apply mul_right_cancel₀ h'
      linear_combination A i 0 * v - N j 0 * u
    · apply mul_right_cancel₀ h
      linear_combination N j 1 * u - A i 1 * v
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
  · linear_combination wedge i 1
  · linear_combination -wedge i 0

private lemma adjugate_residue (nil : N * N = 0) : adjugate N = -N := by
  have h := congrArg Matrix.det nil
  rw [Matrix.det_mul, Matrix.det_zero] at h
  have hd := mul_self_eq_zero.mp h
  rw [Matrix.det_fin_two] at hd
  have h₀ := congrFun (congrFun nil 0) 0
  have h₁ := congrFun (congrFun nil 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h₀ h₁
  have tr : N 1 1 = -N 0 0 := by
    apply eq_neg_of_add_eq_zero_left
    apply mul_self_eq_zero.mp
    linear_combination h₀ + h₁ + 2 * hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, tr]

/-- The image of the residue is fixed and the action on the quotient is
the determinant. Cyclotomic conjugation identifies that determinant. -/
theorem det_of_fixed_kernel {χ : K} (nz : N ≠ 0) (nil : N * N = 0)
    (hw : w ≠ 0) (ker : N *ᵥ w = 0) (fix : A *ᵥ w = w)
    (conj : A * N = χ • (N * A)) : χ * A.det = 1 := by
  have kill : (A - 1) *ᵥ w = 0 := by rw [sub_mulVec, one_mulVec, fix, sub_self]
  have an := common_kernel_adjugate hw kill ker
  rw [adjugate_residue nil, mul_neg, neg_eq_zero, sub_mul, one_mul, sub_eq_zero] at an
  have na := common_kernel_adjugate hw ker kill
  have adj : adjugate (A - 1) = adjugate A - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  rw [adj, mul_sub, mul_one, sub_eq_zero] at na
  have scale : N * A = A.det • N := by
    calc
      N * A = N * adjugate A * A := by rw [na]
      _ = A.det • N := by rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one]
  rw [an, scale, smul_smul] at conj
  exact smul_left_injective K nz (conj.symm.trans (one_smul K N).symm)

end Binary

variable [Current] {D U : Hall} {x : D.Pt}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Z : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}
    {F : CurveAnchor.Legendre.Frame Z}
    {e : Edge D.A U.A} {f : Pass U (line E).H} {C : Coordinate e f}

/-- In the original marking the determinant is unchanged by the endpoint
correction. Only the inverse kernel character scales the transport. -/
theorem up_determinant (Q : Endpoint C F x) (p : D.Route x x)
    (w : Ix → ℚ) (hw : w ≠ 0) (ker : F.N *ᵥ w = 0) (c : ℚ_[2]) (hc : c ≠ 0)
    (read : (Q.tr Q p).val *ᵥ (ψ ∘ w) = c • (ψ ∘ w)) :
    (c⁻¹ • ((Z.toArithmeticSystem.pull f).tr _ _ (Q.a.up Q.a p)).val).det =
      (((D.chi 2 p)⁻¹).val : ℚ_[2]) := by
  let A := c⁻¹ • (Q.tr Q p).val
  let χ := D.chi 2 p
  have nz : F.N₂ ≠ 0 := by
    intro h
    apply F.ne_zero
    apply Matrix.map_injective (ψ).injective
    exact h.trans (Matrix.map_zero _ (map_zero ψ)).symm
  have hw' : ψ ∘ w ≠ 0 := by
    intro h
    apply hw
    funext i
    exact (map_eq_zero ψ).mp (congrFun h i)
  have ker' : F.N₂ *ᵥ (ψ ∘ w) = 0 := by
    funext i
    rw [CurveAnchor.Legendre.Frame.N₂, ← (ψ).map_mulVec, ker, Pi.zero_apply, map_zero,
      Pi.zero_apply]
  have fixed : A *ᵥ (ψ ∘ w) = ψ ∘ w := by
    unfold A
    rw [smul_mulVec, read, inv_smul_smul₀ hc]
  have conj : A * F.N₂ = (χ.val : ℚ_[2]) • (F.N₂ * A) := by
    unfold A
    rw [Matrix.smul_mul, Q.cyclo, Matrix.mul_smul, smul_comm]
  have eq := det_of_fixed_kernel nz F.square_N₂ hw' ker' fixed conj
  let b := GeneralLinearGroup.map ψ Q.B
  let T := (Z.toArithmeticSystem.pull f).tr _ _ (Q.a.up Q.a p)
  have hb : b.val.det * b⁻¹.val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have det : A.det = (c⁻¹ • T.val).det := by
    change (c⁻¹ • (b * T * b⁻¹).val).det = _
    rw [Matrix.det_smul, Matrix.det_smul, Units.val_mul, Units.val_mul, Matrix.det_mul,
      Matrix.det_mul, mul_comm b.val.det T.val.det, mul_assoc T.val.det, hb, mul_one]
  change (c⁻¹ • T.val).det = ((χ⁻¹).val : ℚ_[2])
  rw [← det]
  apply mul_left_cancel₀ (show (χ.val : ℚ_[2]) ≠ 0 from
    (χ.isUnit.map (algebraMap ℤ_[2] ℚ_[2])).ne_zero)
  rw [eq, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]

/-- Normalize on one ray, keeping the fixed rational vector, complex
periods and shifts. All face lifts now have inverse cyclotomic determinant
in the same marking. -/
theorem normalized_with_determinant (br : BettiBranches Z) (leg : IsLegendre Z)
    (spec : LegendreFamily.Spec R) (per : R.P = Z.P)
    (ar : R.toArithmeticSystem = Z.toArithmeticSystem)
    (Q : Endpoint C F x) (hC : e.base C.u = 1) (le : E ≤ D.E) :
    ∃ (Z' : Panel 2 (line E).H Ix) (R' : Coeff (line E).H Ix),
      BettiBranches Z' ∧ IsLegendre Z' ∧ LegendreFamily.Spec R' ∧ R'.P = Z'.P ∧
      R'.toArithmeticSystem = Z'.toArithmeticSystem ∧ Z'.P = Z.P ∧ Z'.shift = Z.shift ∧
      (∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val.det = (((D.chi 2 p)⁻¹).val : ℚ_[2])) ∧
      ∃ v : Ix → ℚ, v ≠ 0 ∧
        ((R'.pull f).tr _ _ Q.a.inertia).val *ᵥ (ψ ∘ v) = ψ ∘ v ∧
        ∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val *ᵥ (ψ ∘ v) = ψ ∘ v := by
  obtain ⟨M⟩ := CurveAnchor.Legendre.common E
  obtain ⟨m,j,hj,hI,hs⟩ := over_one (x := x) C hC le Q.a M
  obtain ⟨w,χ,hw,zero,read⟩ := kernel_character leg.integral (m.project Q)
  obtain ⟨Z',R',br',leg',spec',per',ar',P',shift',_,_,_,_,action⟩ :=
    twist br leg spec per ar j hj χ
  let c := fun p : D.Route x x => χ.scalar (m.g.send rfl rfl p)
  have hc (p) : c p ≠ 0 := χ.scalar_ne_zero _
  have eig (p) : (Q.tr Q p).val *ᵥ (ψ ∘ w) = c p • (ψ ∘ w) := by
    rw [← m.tr Q Q p]
    exact read _
  have up (p) : ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val =
      (c p)⁻¹ • ((Z.toArithmeticSystem.pull f).tr _ _ (Q.a.up Q.a p)).val := by
    change (R'.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val = _
    rw [action]
    exact congrArg (fun t => (χ.scalar t)⁻¹ • (Z.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val) (hs p)
  refine ⟨Z',R',br',leg',spec',per',ar',P',shift',?_,undo Q R' w hw zero c hc eig ?_ up⟩
  · intro p
    rw [up]
    exact up_determinant Q p w hw zero (c p) (hc p) (eig p)
  · change (R'.tr _ _ (f.sendLift _ _ Q.a.inertia)).val = _
    rw [action, hI, χ.scalar_refl, inv_one, one_smul]
    rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic
