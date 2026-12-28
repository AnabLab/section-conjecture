import SectionConjecture.LogBound.PeriodFlags.JetKummerFlag
import SectionConjecture.LogBound.PeriodFlags.TiltCold
import SectionConjecture.LogBound.JointPlan.Centres.DormantParams
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The three preliminary cuts in the target jet coordinates

The mask on the first summand is constant over the coordinate ring.
Affine substitution fixes the degree-zero column. In particular each
kernel is preserved by the marked period, including its Tate factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open Matrix ProductRelations JointPlan.Centres MarkedCharts
open scoped Classical

variable {h d R : ℕ}

private def discard (m : Preliminary) (i : Request h d) : Prop :=
  match m with
  | .full => False
  | .constant => i ≠ DigitBlocks.origin h d
  | .zero | .scalar => True

/-- Projection onto the forbidden coefficients of P. -/
def jetTest (T : Type) [CommRing T] (h d R : ℕ) (m : Preliminary) :
    Matrix (Request h d) (Ix h d R) T :=
  fromCols (diagonal fun i => if discard m i then 1 else 0) 0

def jetCut (h d R : ℕ) (m : Preliminary) : Submodule ℂ (Ix h d R → ℂ) :=
  LinearMap.ker (jetTest ℂ h d R m).mulVecLin

theorem jetTest_ker {T : Type} [CommRing T] (φ : T →+* ℂ) (m : Preliminary) :
    LinearMap.ker ((jetTest T h d R m).map φ).mulVecLin = jetCut h d R m := by
  have e : (jetTest T h d R m).map φ = jetTest ℂ h d R m := by
    ext i (j | j)
    · simp only [jetTest, Matrix.map_apply, fromCols_apply_inl, diagonal_apply]
      split_ifs <;> simp
    · simp [jetTest]
  exact congrArg (fun M : Matrix (Request h d) (Ix h d R) ℂ =>
    LinearMap.ker M.mulVecLin) e

private theorem constant_iff (v : Request h d → ℂ) :
    (∀ i, i ≠ DigitBlocks.origin h d → v i = 0) ↔ v ∈ constantLine h d := by
  rw [constantLine, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v (DigitBlocks.origin h d), ?_⟩
    funext i
    by_cases e : i = DigitBlocks.origin h d
    · simp [e]
    · simp [e, hv i e]
  · rintro ⟨a, rfl⟩ i hi
    simp [hi]

theorem mem_jetCut (m : Preliminary) (x : Ix h d R → ℂ) :
    x ∈ jetCut h d R m ↔ x ∘ Sum.inl ∈ m.polySpace h d := by
  have e : x ∈ jetCut h d R m ↔ ∀ i, discard m i → x (.inl i) = 0 := by
    rw [jetCut, LinearMap.mem_ker, mulVecLin_apply, jetTest, fromCols_mulVec,
      zero_mulVec, add_zero, funext_iff]
    refine forall_congr' fun i => ?_
    rw [mulVec_diagonal]
    by_cases hi : discard m i <;> simp [hi]
  rw [e]
  cases m with
  | constant => exact constant_iff (x ∘ Sum.inl)
  | full => simp [discard, Preliminary.polySpace]
  | zero | scalar => simp [discard, Preliminary.polySpace, funext_iff]

variable {H G : Hall} {A : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}

theorem PolynomialPower.period_origin (pow : PolynomialPower A d V) (v : H.Mark)
    (fixed : ∀ j, (A.P v).val j (.inl ()) = if j = .inl () then 1 else 0) :
    (V.P v).val *ᵥ Pi.single (DigitBlocks.origin h d) 1 =
      Pi.single (DigitBlocks.origin h d) 1 := by
  let x : Request h d → ℂ := Pi.single (DigitBlocks.origin h d) 1
  have e : polynomial ((V.P v).val *ᵥ x) = polynomial x := by
    rw [pow.period_polynomial v _ (expand_letter _ fixed)]
    simp [x]
  funext i
  exact (coeff_polynomial ((V.P v).val *ᵥ x) i).symm.trans
    ((congrArg (fun p => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm i.exp) p) e).trans
      (coeff_polynomial x i))

private theorem PolynomialPower.preserves_polySpace (pow : PolynomialPower A d V) (v : H.Mark)
    (fixed : ∀ j, (A.P v).val j (.inl ()) = if j = .inl () then 1 else 0)
    (m : Preliminary) (x : Request h d → ℂ) (hx : x ∈ m.polySpace h d) :
    (V.P v).val *ᵥ x ∈ m.polySpace h d := by
  cases m with
  | constant =>
    change x ∈ constantLine h d at hx
    change (V.P v).val *ᵥ x ∈ constantLine h d
    rw [constantLine, Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    rw [mulVec_smul, pow.period_origin v fixed]
    exact ⟨c, rfl⟩
  | full => exact Submodule.mem_top
  | zero | scalar =>
    have e : x = 0 := hx
    rw [e, mulVec_zero]
    exact Submodule.zero_mem _

set_option maxHeartbeats 400000 in
/-- No choice of logarithms or lifts enters the invariance of the cuts. -/
theorem tilt_period_jetCut (pow : PolynomialPower A d V) (r : Pass G H)
    (fixed : ∀ v j, (A.P v).val j (.inl ()) = if j = .inl () then 1 else 0)
    (m : Preliminary) (v : G.Mark) (x : Ix h d R → ℂ) (hx : x ∈ jetCut h d R m) :
    (((tilt (jetSum (R := R) V W) R).pull r).P v).val *ᵥ x ∈ jetCut h d R m := by
  let c := tatePeriodUnit ^ (R : ℤ)
  change (GeneralLinearGroup.scalar (Ix h d R) c * (jetSum (R := R) V W).P (r.lift v)).val
    *ᵥ x ∈ _
  rw [Units.val_mul, scalar_val, Matrix.smul_mul, Matrix.one_mul, smul_mulVec]
  apply Submodule.smul_mem
  rw [mem_jetCut, jetSum, Panel.sum_P, glSum_val, fromBlocks_mulVec, zero_mulVec, add_zero]
  exact pow.preserves_polySpace _ (fixed _) m _ ((mem_jetCut m x).mp hx)

end SectionConjecture.LogBound.PeriodFlags
