import SectionConjecture.LogBound.JointPlan.Centres.PaidTablePair

/-!
# The two register tests on the full ambient list

The long register has the moving block to the left of the scalar
columns. The short one is pulled back from the same list, so no
moving, copy or equation variable is available there. Both ambient
tests use exactly the packed vector used for the comparison of flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel.Polylogarithm Scales Coding OutputJets Components
open MarkedWires Restriction
open FactorialColumns (onColumns torusAt withBasis)
open FlagInterpolation (push pull std Tape)
open PolynomialCopies (entries modelTape)
open scoped Alphabet

section Ambient

variable {W I X O : FI} {h d R : ℕ}

local notation "Z₀" => systems W h d R I X O

/-- The long and short tests on a single tape, in the original list order. -/
def ambientPairAt (H : Tape ℂ (ListIndex (Z₀).shape)) (l : ℤ) (w : W.α → ℂ)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : Bool → ℂ) (r s : Bool → X.α → ℂ)
    (o : Bool → O.α → ℂ) : Prop :=
  let v := scalarVector (W := W) D i (t false) (r false) (s false) (o false)
  Sum.elim w v ∘ (listOrder Z₀).symm ∈ H l ∧
    shortVector (t true) (r true) (s true) (o true) ∈
      pull (Groups.matInr (Z₀).shape.extra.α (Z₀).shape.shared.α ℂ) H l

theorem ambientPairAt_iff (P : Tape ℂ W.α) (F : Tape ℂ (LongScalar Z₀)) (l : ℤ)
    (w : W.α → ℂ) (D : Coeff h d R → ℂ) (i : I.α → ℂ)
    (t : Bool → ℂ) (r s : Bool → X.α → ℂ) (o : Bool → O.α → ℂ) :
    ambientPairAt (ambientTape Z₀ P F) l w D i t r s o ↔
      w ∈ P l ∧ scalarPairAt F l D i t r s o := by
  unfold ambientPairAt
  dsimp only
  rw [mem_ambientTape, short_ambientTape, and_assoc]
  rfl

end Ambient

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
  {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
  {F : Type} [Field F] [NumberField F] {θ : F} {P : Nat.Primes}
  {α : F →+* A.jets.field} {q : Coding.OutputJets.Pair A.jets.pointVariables P θ R}
  {b : Polynomials A.jets.pointVariables q.β R} {hR : 1 < R} {anchor : Fin h}
  {a : ℕ} {B : Band} {m : ℕ} {c : ℝ} {k : ℕ} {x : A.jets.pointVariables.α → PowerSeries F}
  (U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
    (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
    (onColumns T W A ι).jets.ordinaryEquationColumn x)
  {side : Bool} (p : Location (onColumns T W A ι) side) (j : Fin R)
  (y : output A.jets.pointVariables → ℂˣ) (Y : output A.jets.pointVariables → ℂ)

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "S₀" => scalarShape A₀ hR anchor
local notation "F₀" => PolynomialCopies.model S₀ hR anchor (Request h d)
local notation "c₀" => playbackScale R (q.a * b.a)
local notation "M₀" => modelTape S₀ hR anchor (I := Request h d) Y
  (c₀ • taylorLifts p j tatePeriodUnit y Y (Sum.inr 2) (Sum.inr 5) hR anchor)
local notation "sys₀" => FactorialColumns.systems V₀ T W h d R

set_option maxHeartbeats 400000 in
/-- Both comparisons keep the same moving vector and packed scalar vector.
The moving tests may have different active and dormant filtrations. -/
theorem PaidTablePair.ambient {n : ℕ} {depth : ℝ}
    (pair : PaidTablePair U p j y Y n depth)
    (P Q : Tape ℂ W.α) (l : ℤ) (w : W.α → ℂ) (D : Coeff h d R → ℂ)
    (i : (FixedColumns.equations V₀ T R).α → ℂ) (t : Bool → ℂ)
    (r s : Bool → (FixedColumns.inputs V₀ R).α → ℂ)
    (o : Bool → (FixedColumns.output (withBasis V₀) R).α → ℂ) :
    let z := entries S₀ hR anchor (pairInputs i t r s) (copyInputs D)
      (pairOutputs A₀ hR anchor (c₀ • o))
    let C := displacedScalarCorrection p j tatePeriodUnit y Y (.inr 2) (.inr 5)
    let E := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
    (ambientPairAt (ambientTape sys₀ P (push (liftScalarMatrix C) (splitScalarFrame E).tape))
        l w D i t r s o ↔ w ∈ P l ∧ z ∈ M₀ l) ∧
    (ambientPairAt (ambientTape sys₀ Q (splitScalarFrame E).tape)
        l w D i t r s o ↔ w ∈ Q l ∧ z ∈ translationTape F₀ Y l) := by
  intro z C E
  obtain ⟨active, dormant⟩ := pair.scalar D i t r s o l
  exact ⟨(ambientPairAt_iff _ _ _ _ _ _ _ _ _ _).trans (and_congr_right' active.symm),
    (ambientPairAt_iff _ _ _ _ _ _ _ _ _ _).trans (and_congr_right' dormant.symm)⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
