import SectionConjecture.LogBound.JointPlan.Centres.PhysicalScalarLevels
import SectionConjecture.LogBound.JointPlan.Centres.FactorialLayout
import SectionConjecture.LogBound.PolynomialCopies.PackedInverse

/-!
# Original scalar slots in the paired polynomial model

Polynomial inputs are indexed by requests. The duplicate and equations
are present once, and the shared constant, two inputs and output occur
once per side. The two output vectors are padded by one zero degree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PolyAction
open PadicSchanuel.Polylogarithm MvPolynomial Matrix
open Restriction RegisterMatch PolynomialCopies
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    (A : HodgeData (systems W h d R I X O).shape H) (hR : 1 < R) (a : Fin h)

/-- At the factorial layout this is definitionally the parameter list
used by the arithmetic receiver. -/
def scalarParameters : Parameters where
  moving := W
  y := FI.of (Fin h)
  q := A.outputVariables
  equations := I
  inputs := X
  sel := A.endpointSlot
  anchor := a
  R := R
  large := hR

abbrev scalarShape : Shape := (scalarParameters A hR a).model

theorem scalarParameters_onColumns {S : MarkedWires.Shape} (T W : FI) (b : HodgeData S H)
    (ι : b.jets.equationGenerators.α ↪ T.α) :
    scalarParameters (FactorialColumns.onColumns T W b ι) hR a =
      FactorialColumns.parameters b.jets.pointVariables T W hR
        (fun j => b.jets.torusAndLie (.inl j)) a := rfl

def copyInputs (D : Coeff h d R → ℂ) : Request h d → Mon (Fin h) (R - 1) → ℂ :=
  fun i m => D (i, (FactorialColumns.requests h (R - 1)).symm m)

theorem copyInputs_poly (D : Coeff h d R → ℂ) (i : Request h d) :
    fromCoeffs (copyInputs D i) = Extension.row D i := by
  rw [fromCoeffs_apply, Extension.row, Centres.polynomial]
  symm
  refine Fintype.sum_equiv (FactorialColumns.requests h (R - 1)) _ _ fun p => ?_
  rw [copyInputs, Equiv.symm_apply_apply] <;> rfl

theorem shift_eq_translate {σ : Type} (z : σ → ℂ) :
    Extension.shift z = MvPolynomial.translate z := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [Extension.shift, aeval_X, MvPolynomial.translate_X, add_comm]

local notation "S₀" => scalarShape A hR a

def pairOutputs (o : Bool → O.α → ℂ) : (S₀).Out → ℂ :=
  fun j => coeff j.2.val (Extension.out A (o j.1))

theorem pairOutputs_poly (o : Bool → O.α → ℂ) (b : Bool) :
    (S₀).outPoly (pairOutputs A hR a o) b = Extension.out A (o b) := by
  change fromCoeffs (coeffVec (2 * R - 1) (Extension.out A (o b))) = _
  exact fromCoeffs_coeffVec (totalDegree_out_lt A A.order_pos _).le

theorem pairOutputs_short (o : Bool → O.α → ℂ) : Short S₀ (pairOutputs A hR a o) := by
  intro b
  rw [pairOutputs_poly]
  exact totalDegree_out_lt A A.order_pos _

def pairInputs (i : I.α → ℂ) (t : Bool → ℂ) (x n : Bool → X.α → ℂ) :
    I.α ⊕ Bool × (Unit ⊕ X.α ⊕ X.α) → ℂ :=
  Sum.elim i fun j => Sum.elim (fun _ => t j.1) (Sum.elim (x j.1) (n j.1)) j.2

theorem pairInputs_levels (i : I.α → ℂ) (t : Bool → ℂ) (x n : Bool → X.α → ℂ) (k : ℤ) :
    (∀ j : (S₀).S, ((S₀).index j : ℤ) < k → pairInputs i t x n j = 0) ↔
      ((R : ℤ) < k → i = 0 ∧ ∀ b, t b = 0 ∧ x b = 0 ∧ n b = 0) := by
  constructor
  · intro ht hk
    exact ⟨funext fun l => ht (.inl l) hk, fun b => ⟨ht (.inr (b, .inl ())) hk,
      funext fun l => ht (.inr (b, .inr (.inl l))) hk,
      funext fun l => ht (.inr (b, .inr (.inr l))) hk⟩⟩
  · rintro hz (j | ⟨b, ⟨⟩ | j | j⟩) hk
    · exact congrFun (hz hk).1 j
    · exact ((hz hk).2 b).1
    · exact congrFun ((hz hk).2 b).2.1 j
    · exact congrFun ((hz hk).2 b).2.2 j

variable {A} {arc : Bool} {b : Location A arc} (E : Extension b)

theorem recenter_copyInputs (D : Coeff h d R → ℂ) :
    recenter S₀ (copyInputs D) (-E.output) = copyInputs (centredCoeff E.endpoint D) := by
  let v : Fin h → ℂ := (-E.output) ∘ A.endpointSlot
  have he : -v = E.endpoint := by
    funext j
    exact (neg_neg (E.output (A.endpointSlot j))).trans (E.same j).symm
  funext i
  have eq := fromCoeffs_center v (copyInputs D i)
  rw [he, copyInputs_poly, ← shift_eq_translate, ← row_centredCoeff, ← copyInputs_poly] at eq
  exact (coeffVec_fromCoeffs (PadicSchanuel.Polylogarithm.center (R - 1) v *ᵥ
    copyInputs D i)).symm.trans ((congrArg (coeffVec (R - 1)) eq).trans
      (coeffVec_fromCoeffs (copyInputs (centredCoeff E.endpoint D) i)))

theorem copyInputs_levels (D : Coeff h d R → ℂ) (k : ℤ) :
    (∀ i (p : Mon (Fin h) (R - 1)), ((R + p.val.degree : ℕ) : ℤ) < k →
      copyInputs (centredCoeff E.endpoint D) i p = 0) ↔ E.copyStep k D := by
  have deg (p : Request h (R - 1)) :
      ((R + (FactorialColumns.requests h (R - 1) p).val.degree : ℕ) : ℤ) =
        (R : ℤ) + p.degree := by
    rw [Nat.cast_add, Finsupp.degree_eq_sum]
    rfl
  constructor
  · intro hD i p hp
    have e := hD i (FactorialColumns.requests h (R - 1) p) ((deg p).trans_lt hp)
    rw [copyInputs, Equiv.symm_apply_apply] at e
    exact e
  · intro hD i p
    obtain ⟨q, rfl⟩ := (FactorialColumns.requests h (R - 1)).surjective p
    rw [deg, copyInputs, Equiv.symm_apply_apply]
    exact hD i q

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
