import SectionConjecture.LogBound.JointPlan.Centres.PaidTable
import SectionConjecture.LogBound.JointPlan.Centres.ScaledTaylorPair

/-!
# Two scalar readings of the paid table

The active Taylor tape and the dormant translation use the same vector
of packed inputs. The clearing integer and Tate period scale both output
lists, so the corresponding scalar readings have their original units.
Only the active tape needs a change of columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel.Polylogarithm Scales Coding OutputJets Components
open FactorialColumns (onColumns torusAt withBasis)
open FlagInterpolation (push std)
open PolynomialCopies (entries modelTape)
open scoped Alphabet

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

set_option maxHeartbeats 400000 in
/-- The exact active and dormant tests at every grade, together with
the column allowances for these very tapes. -/
structure PaidTablePair (n : ℕ) (depth : ℝ) : Prop where
  active : PaidWireColumns F₀ n k depth M₀
    (push (wireMatrix ((F₀).flag (U.physical.step side) Y)) (std fun l => ((F₀).idx l : ℤ)))
  dormant : PaidWireColumns F₀ n k depth (translationTape F₀ Y) (translationTape F₀ Y)
  scalar : ∀ (D : Coeff h d R → ℂ) (i : (FixedColumns.equations V₀ T R).α → ℂ)
    (t : Bool → ℂ) (r s : Bool → (FixedColumns.inputs V₀ R).α → ℂ)
    (o : Bool → (FixedColumns.output (withBasis V₀) R).α → ℂ) (l : ℤ),
    let z := entries S₀ hR anchor (pairInputs i t r s) (copyInputs D)
      (pairOutputs A₀ hR anchor (c₀ • o))
    let C := displacedScalarCorrection p j tatePeriodUnit y Y (.inr 2) (.inr 5)
    let E := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
    (z ∈ M₀ l ↔
      scalarPairAt (push (liftScalarMatrix C) (splitScalarFrame E).tape) l D i t r s o) ∧
    (z ∈ translationTape F₀ Y l ↔
      scalarPairAt (splitScalarFrame E).tape l D i t r s o)

/-- Resolve the wire instances at the abstract shape before specializing
to the polynomial copies of the sampled scalar frame. -/
private theorem PaidWireColumns.at_depth (shape : PadicSchanuel.Polylogarithm.Shape)
    {n : ℕ} {k ε C : ℝ} {F G : FlagInterpolation.Tape ℂ shape.Wire} (hk : 1 ≤ k)
    (active : PaidWireColumns shape n k (k ^ (1 + ε)) F G) (hc : C ≤ k ^ ε)
    (dormant : FlagInterpolation.Tape ℂ shape.Wire) :
    PaidWireColumns shape n k (C * k) F G ∧
    PaidWireColumns shape n k (C * k) dormant dormant :=
  PaidColumns.at_depth hk active hc dormant

set_option maxHeartbeats 400000 in
/-- Specialize the comparison from `paid_table` to the retained depth.
The two positive clearing integers supply the nonzero scalar. -/
theorem paid_table_pair {n : ℕ} {ε C : ℝ} (hk : 1 ≤ (k : ℝ))
    (active : PaidWireColumns F₀ n k ((k : ℝ) ^ (1 + ε)) M₀
    (push (wireMatrix ((F₀).flag (U.physical.step side) Y)) (std fun l => ((F₀).idx l : ℤ))))
    (hc : C ≤ (k : ℝ) ^ ε) :
    PaidTablePair U p j y Y n (C * k) := by
  obtain ⟨price, same⟩ :=
    PaidWireColumns.at_depth F₀ hk active hc (translationTape F₀ Y)
  refine ⟨price, same, ?_⟩
  intro D i t r s o l
  exact paired_taylor_scaled (A := A₀) hR anchor c₀ D i t r s o p j y Y (.inr 2) (.inr 5)
    (playbackScale_ne R (Nat.mul_pos q.positive b.pos)) l

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
