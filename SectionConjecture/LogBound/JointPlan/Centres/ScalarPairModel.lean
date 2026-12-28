import SectionConjecture.LogBound.JointPlan.Centres.ScalarPairLevels

/-!
# Restrict a pinned model to the two scalar flags

Only the centred output coefficients remain to be compared. The
translation, scalar weights, copied-input weights and padded top
degrees have already been accounted for in these statements.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix Restriction PolynomialCopies
open FlagInterpolation (Tape push std push_one)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool} {p : Location A arc}
    (E : Extension p) (hR : 1 < R) (a : Fin h)

local notation "S₀" => scalarShape A hR a
local notation "T₀" => model (scalarShape A hR a) hR a (Request h d)
local notation "L" => LongScalar (systems W h d R I X O)

/-- Compare the additive part on the centred registers. This equation
does not involve the translated output or the grade of a probe. -/
def PairCross (F : (T₀).Lifts ℂ) (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) : Prop :=
  ∀ (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
      (x n : Bool → X.α → ℂ) (b : Bool) (l : O.α),
    ((T₀).cross F *ᵥ inputs S₀ hR a (pairInputs i t x n) (copyInputs D)) (pairSlot A b l) =
      pairCorrection E C D i t x n b l

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
    (x n : Bool → X.α → ℂ) (o : Bool → O.α → ℂ)

set_option maxHeartbeats 400000 in
theorem paired_model_mem (F : (T₀).Lifts ℂ) (low : (T₀).Low F)
    (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) (kill : ∀ u, C (scalarPure u) = 0)
    (cross : PairCross E hR a F C) (k : ℤ) :
    entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a o) ∈
      modelTape S₀ hR a E.output F k ↔
    scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E).tape) k D i t x n o := by
  refine (modelTape_mem_short S₀ hR a (pairInputs i t x n) (copyInputs D)
    (pairOutputs A hR a o) E.output F low (pairOutputs_short A hR a o) k).trans ?_
  erw [recenter_copyInputs hR a E D]
  rw [scalarPairAt_mem E D i t x n o C kill k]
  refine and_congr (copyInputs_levels E D k)
    (and_congr (pairInputs_levels A hR a i t x n k) ?_)
  refine (pairSlot_forall (A := A) hR a k _).trans ?_
  refine forall_congr' fun b => forall_congr' fun l => forall_congr' fun _ => ?_
  erw [Pi.add_apply, pairSlot_translation E hR a o b l,
    cross (centredCoeff E.endpoint D) i t x n b l]

/-- The flag of the pure translation, before specializing the wire indices. -/
def translationTape (s : Shape) (v : s.Q → ℂ) : Tape ℂ s.Wire :=
  push (s.model v 0).val (std fun j => (s.idx j : ℤ))

/-- The zero shear leaves precisely the translated standard tape. -/
theorem translationTape_eq (s : Shape) (v : s.Q → ℂ) :
    translationTape s v = push (s.trans v).val (std fun j => (s.idx j : ℤ)) :=
  congrArg (fun g : GL s.Wire ℂ => push g.val (std fun j => (s.idx j : ℤ)))
    (s.model_zero v)

/-- The dormant identification has no assumptions about multipliers. -/
theorem paired_translation_mem (k : ℤ) :
    entries S₀ hR a (pairInputs i t x n) (copyInputs D) (pairOutputs A hR a o) ∈
      translationTape T₀ E.output k ↔
    scalarPairAt (splitScalarFrame E).tape k D i t x n o := by
  have no : PairCross E hR a 0 0 := by
    intro D' i' t' x' n' b l
    simp [pairCorrection, centredScalarCorrection] <;> rfl
  have eq := paired_model_mem E hR a D i t x n o 0 (T₀).low_zero 0 (fun _ => rfl) no k
  simpa only [modelTape, translationTape, liftScalarMatrix_zero, push_one] using eq

/-- In the actual code the required coefficients are those of the
ordinary Taylor lifts, evaluated on the centred polynomial inputs. -/
theorem pairCross_lifts_iff (p₀ : (S₀).O → (S₀).S → MonomialWeights (S₀).Q)
    (w : (S₀).O → Request h d → MonomialWeights (S₀).Q)
    (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) :
    PairCross E hR a ((T₀).lifts (code S₀ hR a p₀ w) E.output) C ↔
      ∀ (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ)
      (x n : Bool → X.α → ℂ) (b : Bool) (l : O.α),
        coeff (A.outputColumns l).val
          (liftedEffect S₀ (pairInputs i t x n) (copyInputs D) E.output p₀ w b) =
        pairCorrection E C D i t x n b l := by
  unfold PairCross
  refine forall_congr' fun D => forall_congr' fun i => forall_congr' fun t =>
    forall_congr' fun x => forall_congr' fun n => forall_congr' fun b => forall_congr' fun l => ?_
  rw [complex_effect S₀ hR a p₀ w (pairInputs i t x n) (copyInputs D) E.output (pairSlot A b l)]
  rfl

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
