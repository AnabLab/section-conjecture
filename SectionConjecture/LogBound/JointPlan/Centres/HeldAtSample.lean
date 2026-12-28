import SectionConjecture.LogBound.TorusExpansion.RowOriginTable
import SectionConjecture.LogBound.JointPlan.Centres.NominatedSamples

/-!
# The retained comparison at the physical depth

Use the depth already registered on the belt, for both the logarithmic
and the two table estimates. The marked roots determine the seven
physical output coordinates before either moving frame is read.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems DigitWindows
open PadicSchanuel Encoding EncodingParameters Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns MarkedWires
open scoped Alphabet

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

open FlagInterpolation (push)

variable {T W : FI} {h d m a n k N : ℕ} {B : Band} {hR : 1 < R}
    {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} {A : HodgeData S J}
    {ι : A.jets.equationGenerators.α ↪ T.α} {α : F →+* A.jets.field}
    {anchor : Fin h} {f : A.jets.pointVariables.α → PowerSeries F}
    {c T₀ s ε C K : ℝ} {side : Bool} {u t value : ℂˣ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι

set_option maxHeartbeats 400000 in
/-- At every depth in the registered range the prescribed marked values
give both comparisons and the exact nominated reading. -/
theorem HeldReading.at_sample {q : Coding.OutputJets.Pair V₀ P θ R}
    {b : Polynomials V₀ q.β R}
    {U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
      (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
      (A₀).jets.ordinaryEquationColumn f}
    {p : Location A₀ side} {E : Extension p} {clock : ℂ}
    {loc : PaidLocationBounds p B k s T₀ clock a N u t} {logs : Fin h → ℂ}
    (read : HeldReading (A := A) (ι := ι) U p E loc value logs n ε C K)
    {L : Type} [Field L] [CharZero L] [NeZero N] {β θ' : L}
    (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
    (hb : β ≠ 0) (σ : L →+* completedAt none) (base : σ β = value.val)
    {I : Type} [Fintype I] {w : I → completedAt none} {l : I → ℕ+} {g : I → ℝ}
    (X : PointRoots.Sample (V₀).α N σ w l g) {x : ℝ} (hk : 0 < (k : ℝ))
    (lower : (k : ℝ) ≤ x) (upper : x ≤ (k : ℝ) ^ ε * k)
    (near : ∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k)))
    {j : Fin R} (last : j.val + 1 = R)
    {matrix : Matrices W (FixedColumns.equations V₀ T R) (FixedColumns.inputs V₀ R)
      (FixedColumns.output (withBasis V₀) R) h d R} (raw : RawBlocks matrix)
    (active : push (splitScalarFrame E).mat (centredScalarTape E j) = raw.activeScalar)
    (dormant : (splitScalarFrame E).tape = raw.dormantScalar) :
    let y := terminalValues (V := V₀) side
      (M.values (V := V₀) hb σ (X.roots (RingHom.id ℂ)) u t)
    let z := terminalValues (V := V₀) side (sampledValues (A := A₀) B P m k p loc.units value (u ^ N))
    let Z := (A₀).chosenOutputLog z logs
    let Y := nearbyOutputLog z y Z
    (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
      PaidTablePair (A := A) (ι := ι) U p j y Y n x ∧
      SampledRecordAt (A := A₀) p j y Y (.inr 2) (.inr 5) hR anchor
        (playbackScale R (q.a * b.a)) k x C K raw := by
  have le : 1 ≤ x / k := (one_le_div hk).mpr lower
  have cap : x / k ≤ (k : ℝ) ^ ε := (div_le_iff₀ hk).mpr upper
  have near' : ∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x / k * k + k)) := by
    rw [div_mul_cancel₀ _ hk.ne']
    exact near
  obtain ⟨close, paid, display⟩ := read.2 M hb σ base X le cap near' j last
  rw [div_mul_cancel₀ _ hk.ne'] at close paid display
  exact ⟨close, paid, display.record raw read.1 active dormant⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
