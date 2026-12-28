import SectionConjecture.LogBound.MarkedCharts.InverseTate
import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The inverse Tate twist in the original Betti and de Rham frames

For #2720, trmark 338–371. The two Hodge indices increase by R, the
weight increases by 2R, and the period is multiplied by the constant
Tate period to the power R. The transport is the one already used in
the integral frame comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix MarkedCharts
open scoped Kronecker

variable {H : Hall} {I : Type} [DecidableEq I] [Fintype I]

/-- Shift both indices of a mixed Hodge structure together. -/
def tiltFiber (M : MHS I) (a : ℤ) : MHS I where
  W w := M.W (w - (a + a))
  F p := M.F (p - a)
  defined_W _ := M.defined_W _
  opposed := M.opposed.shift a a

theorem tiltFiber_action (M : MHS I) (a : ℤ) (u : HT) :
    ((tiltFiber M a).action u).val = hodgeChar (a, a) u • (M.action u).val := by
  refine (tiltFiber M a).matrix_ext fun i x hx => ?_
  have he : (tiltFiber M a).piece i = M.piece (i - (a, a)) :=
    delignePiece_shift M.W M.F (fun q => conjSub (M.F q)) a a i
  rw [(tiltFiber M a).action_mulVec u hx, smul_mulVec,
    M.action_mulVec u (i := i - (a, a)) (he ▸ hx), smul_smul, ← hodgeChar_add,
    add_comm (a, a), sub_add_cancel]

/-- Tensor by ℚ(−R), preserving the original coordinate labels. -/
def tilt (X : Panel 2 H I) (R : ℕ) : Panel 2 H I where
  toArithmeticSystem := inverseTate X.toArithmeticSystem R
  fiber s := tiltFiber (X.fiber s) R
  weight s t := funext fun _ => congrFun (X.weight s t) _
  morph s t e := ⟨(X.morph s t e).rat, fun _ => (X.morph s t e).map_W _,
    fun _ => (X.morph s t e).map_F _⟩
  P s := GeneralLinearGroup.scalar I (tatePeriodUnit ^ (R : ℤ)) * X.P s
  P_eq s t e := by
    change _ = GeneralLinearGroup.map (algebraMap ℚ ℂ) (X.shift s t e) * _
    rw [X.P_eq s t e, ← mul_assoc, GeneralLinearGroup.scalar_commute, mul_assoc]

omit [DecidableEq I] [Fintype I] in
private theorem tensorScalar {K : Type} [CommRing K] (a : K) (M : Matrix I I K) :
    ReindexedEntries (Equiv.punitProd I) ((a • (1 : Matrix Unit Unit K)) ⊗ₖ M)
      (a • M) := by
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  simp

/-- The comparison to the ordinary tensor is a permutation in both frames. -/
theorem tilt_comparison (X : Panel 2 H I) (R : ℕ) :
    ((Panel.tate 2 H (-(R : ℤ))).tensor X).ReindexedSystem (tilt X R)
      (Equiv.punitProd I) where
  rail := {
    tr := by
      intro s t r
      change ReindexedEntries _ (glTens ((ArithmeticSystem.powers 2 H Unit (-(R : ℤ))).tr s t r,
        X.tr s t r)).val (((ArithmeticSystem.powers 2 H I (-(R : ℤ))).tr s t r) * X.tr s t r).val
      rw [glTens_val, Units.val_mul, ArithmeticSystem.powers_tr, ArithmeticSystem.powers_tr,
        scalarPadic_val, scalarPadic_val, Matrix.smul_mul, Matrix.one_mul]
      exact tensorScalar _ _
    action := by
      intro s u
      change ReindexedEntries _ (((MHS.step Unit (- -(R : ℤ))).tens (X.fiber s)).action u).val
        ((tiltFiber (X.fiber s) R).action u).val
      rw [neg_neg, MHS.tens_action, glTens_val, MHS.step_action, tiltFiber_action]
      exact tensorScalar _ _
  }
  period s := by
    change ReindexedEntries _ (glTens ((Panel.powers 2 H Unit (-(R : ℤ))).P s, X.P s)).val
      (GeneralLinearGroup.scalar I (tatePeriodUnit ^ (R : ℤ)) * X.P s).val
    rw [Panel.powers_P, neg_neg, glTens_val, Units.val_mul, scalar_val, scalar_val,
      Matrix.smul_mul, Matrix.one_mul]
    exact tensorScalar _ _

end SectionConjecture.LogBound.PeriodFlags
