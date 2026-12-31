import SectionConjecture.LogBound.PriceChange.WalkSample
import SectionConjecture.LogBound.JointPlan.Centres.ClockedPaidLocations
import SectionConjecture.LogBound.JointPlan.Centres.SampledPaidPair

/-!
# Scalar walk and Taylor estimates at the same clocked sample

Trwindow 316–352 and trcal 449–475. Use the logarithms continued from
the nominated mark for both comparisons. The cutoff is independent of
the embedding, the sampling depth and the choice of shutter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns ScalarSteps Polylogarithm
open OAI.NumberTheory.RankCircuits.EC TorusExpansion

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

set_option maxHeartbeats 400000 in
/-- Simultaneous estimates at a physical sample, with the logarithm
fixed by continuation from the marked endpoint. -/
def SampledWalkAt (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (c T₀ ε C : ℝ) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    (window : Set G.Mark) (k : ℕ) : Prop :=
  ∀ e s, B.admits e s → ∀ v ∈ window,
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
      (fixed : A.jets.pointVariables = V) (ι : A.jets.equationGenerators.α ↪ T.α),
    let A₀ := onColumns T W A ι
    let seed := tableCodingAt fixed q b
    ∀ {α : F →+* A.jets.field} {anchor : Fin h} {a : ℕ} {f : A.jets.pointVariables.α → PowerSeries F}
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
    ∀ {x : ℝ}, 1 ≤ x →
      (∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k))) →
      let y := terminalValues (V := A.jets.pointVariables) side
        (M.values (V := A.jets.pointVariables) hb σ (X.roots (RingHom.id ℂ)) u t)
      let z := terminalValues (V := A.jets.pointVariables) side
        (sampledValues (A := A₀) B P m k p loc.units
          (Units.mk0 (σ β) ((map_ne_zero σ).mpr hb)) (u ^ N))
      let Z := A₀.chosenOutputLog z (fun j => logs j (r.lift v))
      let Y := nearbyOutputLog z y Z
      (∀ i, Complex.exp (logs i (r.lift v)) = (z (A₀.endpointSlot i)).val) →
      ∀ (j : Fin R), j.val + 1 = R →
        ∀ {radius : ℝ}, U.Germs τ side p.theta p.point A.jets.displacement radius →
        (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
        SmallColumns.WalkSample B R k C y Y ∧
        TaylorEndpoint (PolynomialCopies.model (scalarShape A₀ hR anchor) hR anchor
          (Request h d)) k ε (U.physical.step side) Y
          (playbackScale R (seed.1.a * seed.2.a) •
            taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR anchor)

set_option maxHeartbeats 400000 in
/-- Any common slot budget suffices, so it can also cover the middle
shutter and any other fixed costs. -/
theorem eventually_sampled_walk (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R) (hβ : q.β ≠ 0)
    (c : ℝ) {T₀ C : ℝ} (slot : SampledSlotLimit q.β θ T₀ C)
    {ε : ℝ} (hε : 0 ≤ ε) (small : ε < B.lower / 5)
    {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    {window : Set G.Mark} (comp : IsCompact window) :
    ∀ᶠ k : ℕ in atTop, SampledWalkAt B V T W h d m q b hR c T₀ ε C r logs window k := by
  obtain ⟨N₀, _, limit, _, play⟩ :=
    uniform_playback V T W h d q b hR B c (one_le_two.trans slot.two) hε small
  filter_upwards [play, eventually_sampled_slot_bounds B P m (Nat.card V.α) r logs comp
    (zero_lt_one.trans hR) slot hβ] with k paid slots
  intro e s adm v hv S J A fixed
  subst V
  intro ι A₀ seed α anchor a f U side p L _ _ N _ β θ' M hb σ τ basis he
    I _ w l g X u t loc x hx near y z Z Y mark j last radius germs
  have log := A₀.chosenOutputLog_exp z (fun i => logs i (r.lift v)) mark
  obtain ⟨base, hz, hw, time, close, bounds, timeBound, basisBound, points, rampBound⟩ :=
    slots e s adm v hv T W A ι rfl p loc.units M hb σ τ basis X u t loc.time loc.ramp
      loc.clock loc.points hx near log
  have eq : τ q.β = A.jets.embedding (α q.β) := DFunLike.congr_fun he q.β
  refine ⟨close, ⟨bounds, timeBound, basisBound, points, e, s, adm, rampBound⟩, ?_⟩
  exact table_taylor_endpoint (A := A) (ι := ι) (q := q) (b := b) U p j y Y τ last limit
    paid adm timeBound basisBound points rampBound bounds base (hz.trans eq) he hw time loc.scale
    germs

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
