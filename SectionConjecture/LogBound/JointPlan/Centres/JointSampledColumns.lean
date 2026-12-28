import SectionConjecture.LogBound.JointPlan.Centres.ClockedPaidLocations
import SectionConjecture.LogBound.JointPlan.Centres.AmbientTablePair
import SectionConjecture.LogBound.JointPlan.Centres.SampledAmbientColumns
import SectionConjecture.LogBound.JointPlan.Centres.SampledPaidPair

/-!
# Ambient and packed comparisons at one sampled point

Use the same marked logarithm, its continuation to the physical tuple,
and the same depth on the two lists. The ambient comparison may be
applied to any moving blocks read at this point. The packed table is
already fixed when those blocks are supplied.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems DigitWindows
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns MarkedWires Restriction
open FlagInterpolation (push Tape)
open PolynomialCopies (entries modelTape)
open scoped Alphabet

set_option maxHeartbeats 400000 in
/-- The two paid ambient changes and their exact tests on the common
packed vector. The moving tapes and the raw display can still vary. -/
def SampledDisplayAt {W I X O : FI} {h d R : ℕ} {J : Ranks.Hodge h d R}
    {A : HodgeData (Restriction.systems W h d R I X O).shape J} {side : Bool}
    (p : Location A side) (j : Fin R) (y z : A.outputVariables.α → ℂˣ)
    (Y Z : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)
    (hR : 1 < R) (anchor : Fin h) (scale : ℂ) (k x C K : ℝ) : Prop :=
  let E := torusAt p tatePeriodUnit z Z u f
  let E' := torusAt p tatePeriodUnit y Y u f
  let shift := displacedScalarCorrection p j tatePeriodUnit y Y u f
  let system := Restriction.systems W h d R I X O
  ∀ {δ : ℝ}, δ ≤ C * Real.exp (-x) →
    ∀ {M : Matrices W I X O h d R} (raw : RawBlocks M) (P Q : Tape ℂ W.α),
      MovingColumns raw.activeMoving P δ K → MovingColumns raw.dormantMoving Q δ K →
      push (splitScalarFrame E).mat (centredScalarTape E j) = raw.activeScalar →
      (splitScalarFrame E).tape = raw.dormantScalar →
      let first := ambientTape system P (push (liftScalarMatrix shift) (splitScalarFrame E').tape)
      let second := ambientTape system Q (splitScalarFrame E').tape
      PaidColumns (1 + 4 * (2 * R - 1)) k x M.first.tape first ∧
      PaidColumns (1 + 4 * (2 * R - 1)) k x M.second.tape second ∧
      ∀ (l : ℤ) (w : W.α → ℂ) (D : Coeff h d R → ℂ) (i : I.α → ℂ)
        (t : Bool → ℂ) (r s : Bool → X.α → ℂ) (o : Bool → O.α → ℂ),
        let S := scalarShape A hR anchor
        let v := entries S hR anchor (pairInputs i t r s) (copyInputs D)
          (pairOutputs A hR anchor (scale • o))
        let lifts := taylorLifts p j tatePeriodUnit y Y u f hR anchor
        (ambientPairAt first l w D i t r s o ↔
          w ∈ P l ∧ v ∈ modelTape S hR anchor (I := Request h d) Y (scale • lifts) l) ∧
        (ambientPairAt second l w D i t r s o ↔
          w ∈ Q l ∧ v ∈ translationTape (PolynomialCopies.model S hR anchor (Request h d)) Y l)

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

private theorem eventually_clock_budget (B : Band) (θ : F) (T₀ : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {e s : ℝ}, B.admits e s → ∀ (τ : F →ₐ[ℚ] ℂ) {z : ℂ},
      let budget := Real.exp ((k : ℝ) ^ s)
      (z = τ θ ∨ (‖z‖ ≤ max 1 T₀ ∧ ‖z⁻¹‖ ≤ budget)) →
      ‖z‖ ≤ budget ∧ ‖z⁻¹‖ ≤ budget := by
  obtain ⟨C, slot⟩ := sampled_slot_constant θ θ T₀
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop C
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hn.eventually grow] with k hk large
  intro e s adm τ z budget clock
  have floor : 1 / 2 ≤ s := by linarith [(B.admitted_common adm).floor]
  have le : Real.exp C ≤ budget :=
    Real.exp_le_exp.mpr (large.trans (Real.rpow_le_rpow_of_exponent_le hk floor))
  rcases clock with rfl | h
  · exact ⟨(slot.common τ).1.trans le, (slot.common τ).2.trans le⟩
  · exact ⟨h.1.trans (slot.arc.trans le), h.2⟩

set_option maxHeartbeats 400000 in
/-- One depth controls the point error, the two packed comparisons and
both displayed matrices. All readings use the same physical marking. -/
def JointSampledAt (B : Band) (V T W : FI) (h d m a : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (c T₀ ε C K : ℝ) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    (window : Set G.Mark) (n k : ℕ) : Prop :=
  ∀ e s, B.admits e s → ∀ v ∈ window,
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (fixed : A.jets.pointVariables = V) (ι : A.jets.equationGenerators.α ↪ T.α),
    let A₀ := onColumns T W A ι
    let seed := tableCodingAt fixed q b
    ∀ {α : F →+* A.jets.field} {anchor : Fin h} {f : A.jets.pointVariables.α → PowerSeries F}
      (U : SmallColumns.Table α seed.1 seed.2 T W d hR
        (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
        anchor a B m c k A₀.jets.ordinaryEquationColumn f)
      {side : Bool} (p : Location A₀ side)
      {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N] {β θ' : L}
      (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
      (hb : β ≠ 0) (σ : L →+* completedAt none) (τ : F →ₐ[ℚ] ℂ),
      σ β = τ q.β → τ.toRingHom = A.jets.embedding.comp α →
    ∀ {I : Type} [Fintype I] {w : I → completedAt none} {l : I → ℕ+} {g : I → ℝ}
      (X : PointRoots.Sample A.jets.pointVariables.α N σ w l g) (u t : ℂˣ),
    ∀ (loc : PaidLocationBounds p B k s T₀ (τ θ) a N u t),
      A.jets.EquationSize ((k : ℝ) ^ (B.τ₁ / 2)) →
    ∀ {D : ℝ}, 1 ≤ D → D ≤ (k : ℝ) ^ ε →
      let x := D * k
      (∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k))) →
      let y := terminalValues (V := A.jets.pointVariables) side
        (M.values (V := A.jets.pointVariables) hb σ (X.roots (RingHom.id ℂ)) u t)
      let z := terminalValues (V := A.jets.pointVariables) side
        (sampledValues (A := A₀) B P m k p loc.units (Units.mk0 (σ β) ((map_ne_zero σ).mpr hb)) (u ^ N))
      let Z := A₀.chosenOutputLog z (fun j => logs j (r.lift v))
      let Y := nearbyOutputLog z y Z
      (∀ i, Complex.exp (logs i (r.lift v)) = (z (A₀.endpointSlot i)).val) →
      ∀ (j : Fin R), j.val + 1 = R →
        ∀ {radius : ℝ}, U.Germs τ side p.theta p.point A.jets.displacement radius →
        (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
        PaidTablePair (A := A) (ι := ι) U p j y Y n x ∧
        SampledDisplayAt (A := A₀) p j y z Y Z (.inr 2) (.inr 5) hR anchor
          (playbackScale R (seed.1.a * seed.2.a)) k x C K

set_option maxHeartbeats 400000 in
/-- Upgrade the certificate retained with a table without reselecting its
exponent, the charge bound or the polynomial data. -/
theorem eventually_joint_of_sampled_pair (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (hR : 1 < R) (hβ : q.β ≠ 0) {a : ℕ} (ha : 0 < a)
    (T₀ C K : ℝ) (hK : 0 ≤ K) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    {window : Set G.Mark} (comp : IsCompact window) :
    ∀ᶠ k : ℕ in atTop, ∀ {b : Polynomials V q.β R} {c ε : ℝ} {n : ℕ},
      SampledPairAt B V T W h d m q b hR c T₀ ε r logs window n k →
      JointSampledAt B V T W h d m a q b hR c T₀ ε C K r logs window n k := by
  have pos := zero_lt_one.trans hR
  filter_upwards [eventually_ge_atTop 1, eventually_clock_budget B θ T₀,
    eventually_terminal_logs B P m r logs comp pos q.β hβ,
    eventually_sampled_columns B V T W h d R C K hK pos ha] with k hk clockCost terminal columns
  intro b c ε n pair e s adm v hv S J A fixed ι A₀ seed α anchor f U side p
    L _ _ N _ β θ' M hb σ τ basis he I _ w l g X u t loc eqs D hD depth
    x near y z Z Y mark j last radius germs
  let budget := Real.exp ((k : ℝ) ^ s)
  have hp := loc.units
  have ht := loc.time
  have hu := loc.ramp
  have clock := loc.clock
  have point := loc.points
  have hs := loc.scale
  have log := A₀.chosenOutputLog_exp z (fun i => logs i (r.lift v)) mark
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : (k : ℝ) ≤ x := le_mul_of_one_le_left (Nat.cast_nonneg _) hD
  obtain ⟨close, paid⟩ :=
    pair e s adm v hv A fixed ι U p hp M hb σ τ basis he X u t ht hu clock point
      (hk'.trans hx) near log j last hs germs depth
  refine ⟨close, paid, ?_⟩
  have pts (i) : ‖p.point i‖ ≤ budget ∧ ‖(p.point i)⁻¹‖ ≤ budget :=
    ⟨(point i).1.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hk' (B.admitted_common adm).height.le)), (point i).2⟩
  obtain ⟨_, _, bound⟩ := terminal e s adm v hv T W A ι p hp τ (u ^ N) hu
    (clockCost adm τ clock) pts
  have eq : Units.mk0 (τ q.β) ((map_ne_zero τ).mpr hβ) =
      Units.mk0 (σ β) ((map_ne_zero σ).mpr hb) := Units.ext basis.symm
  rw [eq] at bound
  have hr : ‖(u ^ N).val‖ ≤ 1 := by
    rw [hu]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have upper : s ≤ 1 := adm.2.2.trans (by unfold Band.δ; linarith [B.positive])
  have inv (i) : ‖(p.point i)⁻¹‖ ≤ Real.exp k :=
    (point i).2.trans (Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hk' upper))
  unfold SampledDisplayAt
  refine fun {δ} hδ {matrices} raw P' Q ma md first second => ?_
  obtain ⟨price, same⟩ := columns A fixed ι p hp P m M hb σ X u t hx hδ eqs hs ht hr
    (fun i => (point i).1) inv near j Z bound raw P' Q ma md first second
  exact ⟨price, same, PaidTablePair.ambient (A := A) (ι := ι) U p j y Y paid P' Q⟩

/-- Choose one inverse exponent before the scale for the two joint
comparisons at either terminal point of the compact window. -/
theorem eventually_joint_sampled_columns (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R) (hβ : q.β ≠ 0)
    {a : ℕ} (ha : 0 < a) (c T₀ ε C K : ℝ) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (small : ε < B.lower / 5)
    {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    {window : Set G.Mark} (comp : IsCompact window) :
    ∃ n : ℕ, ∀ᶠ k : ℕ in atTop,
      JointSampledAt B V T W h d m a q b hR c T₀ ε C K r logs window n k := by
  obtain ⟨n, pair⟩ :=
    eventually_sampled_paid_pair B V T W h d m q b hR hβ c T₀ hε small r logs comp
  refine ⟨n, ?_⟩
  filter_upwards [pair, eventually_joint_of_sampled_pair B V T W h d m q hR hβ ha T₀ C K hK
    r logs comp] with k paid joint
  exact joint paid

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
