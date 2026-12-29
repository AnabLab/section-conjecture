import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSampledOutput
import SectionConjecture.LogBound.JointPlan.Centres.AmbientPhysicalColumns

/-!
# Active and dormant columns at one sampled endpoint

Fix the point and padding slots before the scale. The location, power
of the marking, logarithm determinations and displacement depth may all
vary. The two comparisons use the actual factorial tuple at the endpoint
of this leg and the original two tapes of the nominated display.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open PadicSchanuel Encoding EncodingParameters Arith
open MarkedWires Equations.Jet Filter Scales Coding FactorialColumns Restriction
open PriceBounds MovingGates.Radial
open FlagInterpolation (push Tape)
open scoped Alphabet

set_option maxHeartbeats 400000 in
/-- The point error at depth x+k supplies both errors at depth x.
The equation bound is on the original list, before padding. -/
theorem eventually_sampled_columns (B : Band) (V T W : FI) (h d R : ℕ)
    (C K : ℝ) (hK : 0 ≤ K) (hR : 0 < R) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
      (a : HodgeData S H), a.jets.pointVariables = V →
      ∀ (ι : a.jets.equationGenerators.α ↪ T.α) {arc : Bool}
        (p : Location (onColumns T W a ι) arc) (hp : ∀ j, p.point j ≠ 0)
        (q : Nat.Primes) (m : ℕ) {F : Type} [Field F] [CharZero F] {N : ℕ} [NeZero N]
        {β θ : F} (U : ShutterRoots.Marking N (multiplier q ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) β θ) (hβ : β ≠ 0) (σ : F →+* completedAt none)
        {L : Type} [Fintype L] {w : L → completedAt none} {e : L → ℕ+} {g : L → ℝ}
        (X : PointRoots.Sample a.jets.pointVariables.α N σ w e g) (u t : ℂˣ) {x δ : ℝ},
        (k : ℝ) ≤ x → δ ≤ C * Real.exp (-x) →
        a.jets.EquationSize ((k : ℝ) ^ (B.τ₁ / 2)) →
        p.inputScale = (onColumns T W a ι).scales c →
        (t ^ N).val = p.theta → ‖(u ^ N).val‖ ≤ 1 →
        (∀ j, ‖p.point j‖ ≤ Real.exp ((k : ℝ) ^ (B.α + 10 * B.upper))) →
        (∀ j, ‖(p.point j)⁻¹‖ ≤ Real.exp k) →
        (∀ j, ‖X.value j - p.point j‖ ≤ Real.exp (-(x + k))) →
        ∀ (i : Fin R) (Z : OutputJets.output a.jets.pointVariables → ℂ),
        (∀ j, ‖Z j‖ ≤ (k : ℝ) ^ 2) →
        let y := terminalValues (V := a.jets.pointVariables) arc
          (U.values (V := a.jets.pointVariables) hβ σ (X.roots (RingHom.id ℂ)) u t)
        let z := terminalValues (V := a.jets.pointVariables) arc
          (sampledValues (A := onColumns T W a ι) B q m k p hp (Units.mk0 (σ β) ((map_ne_zero σ).mpr hβ)) (u ^ N))
        let Y := nearbyOutputLog z y Z
        let E := torusAt p tatePeriodUnit z Z (.inr 2) (.inr 5)
        let E' := torusAt p tatePeriodUnit y Y (.inr 2) (.inr 5)
        let shift := displacedScalarCorrection p i tatePeriodUnit y Y (.inr 2) (.inr 5)
        let system := FactorialColumns.systems a.jets.pointVariables T W h d R
        ∀ {M : Matrices W (FixedColumns.equations a.jets.pointVariables T R)
            (FixedColumns.inputs a.jets.pointVariables R)
            (FixedColumns.output (withBasis a.jets.pointVariables) R) h d R}
          (r : RawBlocks M) (P Q : Tape ℂ W.α),
          MovingColumns r.activeMoving P δ K → MovingColumns r.dormantMoving Q δ K →
          push (splitScalarFrame E).mat (centredScalarTape E i) = r.activeScalar →
          (splitScalarFrame E).tape = r.dormantScalar →
          PaidColumns (1 + 4 * (2 * R - 1)) k x M.first.tape
            (ambientTape system P (push (liftScalarMatrix shift) (splitScalarFrame E').tape)) ∧
          PaidColumns (1 + 4 * (2 * R - 1)) k x M.second.tape
            (ambientTape system Q (splitScalarFrame E').tape) := by
  have estimate := eventually_physical_columns B W (FixedColumns.equations V T R)
    (FixedColumns.inputs V R) (FixedColumns.output (withBasis V) R) h d R C K hK
    (Nat.card (OutputJets.output V)) hR tatePeriodUnit hc
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (1 : ℝ)), hn.eventually estimate] with k hk price
  intro S H a hV
  subst V
  intro ι arc p hp q m F _ _ N _ β θ U hβ σ L _ w e g X u t x δ hx hδ eqs scale ht hu
    forward inv near i Z hZ y z Y E E' shift system M r P Q ma md active dormant
  obtain ⟨sameRamp, sameFac, sameTime, rampBound, fac, ideal, _, pointDiff, logDiff, _⟩ :=
    physical_sampled_output B q m k T W a ι p hp U hβ σ X u t ht hu (hk.trans hx) inv near Z
  have padded := equationSize_onColumns T W a ι eqs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact price p y z (.inr 2) (.inr 5) hx hδ rfl padded sameRamp sameFac sameTime rampBound fac
    ideal forward pointDiff scale i Z Y hZ logDiff r P Q ma md active dormant

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
