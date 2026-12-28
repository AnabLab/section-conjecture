import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import SectionConjecture.LogBound.PeriodFlags.ProductLeibniz

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ}

variable {K : Type} [Field K] [CharZero K]

section Helpers

omit [CharZero K] in
/-- In degree zero every differentiation matrix vanishes. -/
private lemma diffMat_request_zero (i : Fin h) :
    (diffMat (Request.exp (h := h) (d := 0)) i : Matrix (Request h 0) (Request h 0) K) = 0 := by
  ext α β
  refine ite_eq_right_iff.2 fun he => ?_
  have hi := congrFun he i
  have hb := β.exp_le i
  simp only [Pi.add_apply, Pi.single_eq_same] at hi
  omega

/-- A rational matrix sent to `H.A` and evaluated at `φ` is its image in `K`. -/
private lemma map_rat_eval {m k : Type} (φ : H.A →+* K) (M : Matrix m k ℚ) :
    (M.map (algebraMap ℚ H.A)).map φ = M.map (algebraMap ℚ K) := by
  rw [Matrix.map_map, ← RingHom.coe_comp,
    Subsingleton.elim (φ.comp (algebraMap ℚ H.A)) (algebraMap ℚ K)]

/-- A derivation over `ℚ` kills the entries of a rational matrix. -/
private lemma map_rat_derivation {m k : Type} (δ : Derivation ℚ K K) (M : Matrix m k ℚ) :
    (M.map (algebraMap ℚ K)).map δ = 0 := by
  ext i j
  exact δ.map_algebraMap (M i j)

end Helpers

/-- The signed multiplication maps propagate the boundary row
to the negative differentiation matrices of the coefficient columns. -/
theorem PolynomialPower.matrix_eq {A : Panel 2 H (Unit ⊕ Fin h)}
    {d : ℕ} {P : Panel 2 H (Request h d)} (pow : PolynomialPower A d P)
    (sound : A.Sound) (φ : H.A →+* K) (δ : Derivation ℚ K K)
    (v : Fin h → K) (row : A.matrix φ δ = boundaryConnection v) :
    P.Sound ∧ P.matrix φ δ =
      -∑ i, v i • (diffMat (Request.exp (h := h) (d := d)) i :
        Matrix (Request h d) (Request h d) K) := by
  have : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  have : Clarity := Clarity.holds
  have : HorizontalClosure := HorizontalClosure.of_prerequisites
  induction pow with
  | zero =>
    refine ⟨Panel.Sound.powers 2 H (Request h 0) 0, ?_⟩
    rw [Panel.powers_matrix]
    simp only [diffMat_request_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  | @succ m P Q _ f epi _ dr ih =>
    obtain ⟨hP, hm⟩ := ih
    have hPA : (P.tensor A).Sound := hP.tensor sound
    have hQ : Q.Sound := Panel.Sound.epi f epi hPA
    refine ⟨hQ, ?_⟩
    -- The quotient map has the fixed rational matrix `productMatrix` in both frames.
    have hM : f.dR.map φ = (productMatrix h m).map (algebraMap ℚ K) := by
      rw [dr, map_rat_eval]
    have onto : Surjective ((productMatrix h m).map (algebraMap ℚ K)).mulVec :=
      hM ▸ (f.dR_surj φ).mp epi
    -- So the derivative term of the horizontality square vanishes.
    have c := f.commutes hPA hQ φ δ
    rw [hM, map_rat_derivation, add_zero, Panel.tensor_matrix hP sound, hm, row] at c
    exact Groups.mat_cancel_right onto (c.trans (productMatrix_leibniz m v).symm)

end SectionConjecture.LogBound.PeriodFlags
