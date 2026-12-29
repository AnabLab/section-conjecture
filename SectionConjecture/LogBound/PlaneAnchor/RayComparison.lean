import SectionConjecture.LogBound.PlaneAnchor.LimitColumns
import SectionConjecture.LogBound.CurveAnchor.Projection

/-!
# Comparing corrected tensor markings along a ray

This proves C2.14 of the plan on issue #2721, as stated in issue #3445.
The quotient annihilates the Hom residue, so the two logarithmic factors
depend only on the difference of their parameters before taking a limit.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitColumns

open Matrix Filter
open scoped Topology Kronecker Matrix.Norms.Elementwise

namespace RayComparison

/-- The quotient cancels the two logarithmic tensor factors at finite parameter. -/
theorem project_log {n y : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = 0)
    (Q : Matrix y (n × Fin 2) ℂ) (hq : Q * homLog A L = 0) (z w : ℂ) :
    Q * ((1 + z • A) ⊗ₖ (1 - w • L)ᵀ) =
      Q * ((1 + (z - w) • A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let X := A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let Y := (1 : Matrix n n ℂ) ⊗ₖ Lᵀ
  have hqxy : Q * X = Q * Y := by
    apply sub_eq_zero.mp
    simpa only [homLog, Matrix.mul_sub] using hq
  have hxx : X * X = 0 := by
    dsimp only [X]
    rw [← mul_kronecker_mul, hA, zero_kronecker]
  have hxy : X * Y = Y * X := by
    dsimp only [X, Y]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hqxy0 : Q * X * Y = 0 := by
    rw [Matrix.mul_assoc, hxy, ← Matrix.mul_assoc, ← hqxy, Matrix.mul_assoc, hxx,
      Matrix.mul_zero]
  have left : (1 + z • A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + z • X := by
    rw [add_kronecker, one_kronecker_one, smul_kronecker]
  have right : (1 : Matrix n n ℂ) ⊗ₖ (1 - w • L)ᵀ = 1 - w • Y := by
    rw [transpose_sub, transpose_one, transpose_smul, sub_eq_add_neg, ← neg_smul,
      kronecker_add, one_kronecker_one, kronecker_smul, neg_smul, sub_eq_add_neg]
  have factor : ((1 + z • A) ⊗ₖ (1 - w • L)ᵀ) = (1 + z • X) * (1 - w • Y) := by
    rw [← left, ← right, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [factor, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    hqxy0, smul_zero, add_zero, ← hqxy, add_sub_assoc, ← sub_smul]
  rw [add_kronecker, one_kronecker_one, smul_kronecker, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul]

end RayComparison

/-- Compare the full ray matrix in the original two markings. The marking
changes B and C act on the two period matrices on the left, so C acts by
inverse transpose on the second tensor factor. -/
theorem ray_comparison {n y ι : Type} [Fintype n] [DecidableEq n] [Fintype y]
    (A : Matrix n n ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A * A = 0) (hL : L * L = 0)
    (Q : Matrix y (n × Fin 2) ℂ) (hq : Q * homLog A L = 0)
    (B : GL n ℂ) (C : GL (Fin 2) ℂ)
    (P : ι → GL n ℂ) (R : ι → GL (Fin 2) ℂ)
    (U : ι → Matrix n n ℂ) (V : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (z w : ι → ℂ) {l : Filter ι}
    (hp : ∀ᶠ i in l, B.val * (P i).val = (1 + z i • A) * U i)
    (hr : ∀ᶠ i in l, C.val * (R i).val = (1 + w i • L) * V i)
    {U₀ : Matrix n n ℂ} {V₀ : Matrix (Fin 2) (Fin 2) ℂ} {d : ℂ}
    (hu : Tendsto U l (𝓝 U₀)) (hv : Tendsto V l (𝓝 V₀)) (inv : IsUnit V₀)
    (hd : Tendsto (fun i => z i - w i) l (𝓝 d)) :
    Tendsto (fun i => Q * (B.val ⊗ₖ C.invᵀ) * ((P i).val ⊗ₖ (R i).invᵀ)) l
      (𝓝 (Q * (((1 + d • A) * U₀) ⊗ₖ (V₀⁻¹)ᵀ))) := by
  have ci := continuousAt_matrix_inv V₀ (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext; simp]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp inv).ne_zero)
  have hvi := ci.tendsto.comp hv
  have hu' : Tendsto (fun i ↦ (1 + (z i - w i) • A) * U i) l
      (𝓝 ((1 + d • A) * U₀)) :=
    (tendsto_const_nhds.add (hd.smul tendsto_const_nhds)).mul hu
  have ck : Continuous (fun p : Matrix n n ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
      p.1 ⊗ₖ p.2ᵀ) := by
    apply continuous_matrix
    intro i j
    exact (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem j.2 i.2)
  have hk := (ck.tendsto (((1 + d • A) * U₀), V₀⁻¹)).comp (hu'.prodMk_nhds hvi)
  have cq : Continuous (fun T : Matrix (n × Fin 2) (n × Fin 2) ℂ ↦ Q * T) :=
    continuous_const.matrix_mul continuous_id
  refine ((cq.tendsto _).comp hk).congr' ?_
  filter_upwards [hp, hr] with i hi hj
  have hdual : C.invᵀ * (R i).invᵀ = (1 - w i • L)ᵀ * ((V i)⁻¹)ᵀ := by
    calc
      _ = ((C * R i)⁻¹.val)ᵀ := by
        change C⁻¹.valᵀ * (R i)⁻¹.valᵀ = _
        rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]
      _ = _ := by
        rw [CurveAnchor.invert_log L hL (C * R i) (V i) (w i) hj, transpose_mul]
  symm
  calc
    Q * (B.val ⊗ₖ C.invᵀ) * ((P i).val ⊗ₖ (R i).invᵀ) =
        Q * ((B.val * (P i).val) ⊗ₖ (C.invᵀ * (R i).invᵀ)) := by
      rw [Matrix.mul_assoc, ← mul_kronecker_mul]
    _ = Q * (((1 + z i • A) * U i) ⊗ₖ ((1 - w i • L)ᵀ * ((V i)⁻¹)ᵀ)) := by
      rw [hi, hdual]
    _ = (Q * ((1 + z i • A) ⊗ₖ (1 - w i • L)ᵀ)) * (U i ⊗ₖ ((V i)⁻¹)ᵀ) := by
      rw [mul_kronecker_mul, Matrix.mul_assoc]
    _ = Q * (((1 + (z i - w i) • A) * U i) ⊗ₖ ((V i)⁻¹)ᵀ) := by
      rw [RayComparison.project_log A L hA Q hq, Matrix.mul_assoc, ← mul_kronecker_mul,
        Matrix.one_mul]

end SectionConjecture.LogBound.PlaneAnchor.LimitColumns
