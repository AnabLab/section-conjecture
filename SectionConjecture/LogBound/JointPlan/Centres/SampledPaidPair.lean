import SectionConjecture.LogBound.JointPlan.Centres.PaidTablePair
import SectionConjecture.LogBound.JointPlan.Centres.SampledSlotBounds

/-!
# The paid scalar pair at a sampled terminal point

Choose the slot budget on the compact window and the two column
exponents on the fixed registers. The marking, Hodge data, shutter
and depth are supplied only after the common cutoff. The active
matrix comparison uses the logarithm continued from the ideal mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

/-- Transport both parts of the fixed coding data at once, since the
polynomials depend on the primitive element of the switch pair. -/
def tableCodingAt {V V' : FI} (fixed : V' = V) (q : Coding.OutputJets.Pair V P θ R)
    (b : Polynomials V q.β R) : Σ q' : Coding.OutputJets.Pair V' P θ R, Polynomials V' q'.β R := by
  subst V'
  exact ⟨q, b⟩

set_option maxHeartbeats 400000 in
/-- All marked tables at one scale, with the exponent fixed before the
location, sampling depth and Hodge datum are selected. -/
def SampledPairAt (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (c T₀ ε : ℝ) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    (window : Set G.Mark) (n k : ℕ) : Prop :=
  ∀ e s, B.admits e s → ∀ v ∈ window,
      ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J)
        (fixed : A.jets.pointVariables = V) (ι : A.jets.equationGenerators.α ↪ T.α),
      let A₀ := onColumns T W A ι
      let budget := Real.exp ((k : ℝ) ^ s)
      let seed := tableCodingAt fixed q b
      ∀ {α : F →+* A.jets.field} {anchor : Fin h} {a : ℕ}
        {f : A.jets.pointVariables.α → PowerSeries F}
        (U : SmallColumns.Table α seed.1 seed.2 T W d hR
          (fun i => A.jets.torusAndLie (.inl i)) (fun i => A.jets.torusAndLie (.inr i))
          anchor a B m c k A₀.jets.ordinaryEquationColumn f)
        {side : Bool} (p : Location A₀ side) (hp : ∀ i, p.point i ≠ 0)
        {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N] {β θ' : K}
        (M : ShutterRoots.Marking N (multiplier P ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
        (hb : β ≠ 0) (σ : K →+* completedAt none) (τ : F →ₐ[ℚ] ℂ),
        σ β = τ q.β → τ.toRingHom = A.jets.embedding.comp α →
      ∀ {L : Type} [Fintype L] {w : L → completedAt none} {l : L → ℕ+} {g : L → ℝ}
        (X : PointRoots.Sample A.jets.pointVariables.α N σ w l g) (u t : ℂˣ),
        (t ^ N).val = p.theta → ‖(u ^ N).val‖ = Real.exp (-((k : ℝ) ^ s)) →
        (p.theta = τ θ ∨ (‖p.theta‖ ≤ max 1 T₀ ∧ ‖p.theta⁻¹‖ ≤ budget)) →
        (∀ i, ‖p.point i‖ ≤ Real.exp ((k : ℝ) ^ (B.α + 10 * B.upper)) ∧
          ‖(p.point i)⁻¹‖ ≤ budget) →
      ∀ {x : ℝ}, 1 ≤ x → (∀ i, ‖X.value i - p.point i‖ ≤ Real.exp (-(x + k))) →
        let y := terminalValues (V := A.jets.pointVariables) side
          (M.values (V := A.jets.pointVariables) hb σ (X.roots (RingHom.id ℂ)) u t)
        let z := terminalValues (V := A.jets.pointVariables) side
          (sampledValues (A := A₀) B P m k p hp (Units.mk0 (σ β) ((map_ne_zero σ).mpr hb)) (u ^ N))
        let Z := A₀.chosenOutputLog z (fun j => logs j (r.lift v))
        let Y := nearbyOutputLog z y Z
        (∀ i, Complex.exp (tatePeriod * Z i) = (z i).val) →
        ∀ (j : Fin R), j.val + 1 = R → p.inputScale = A₀.scales a →
          ∀ {radius D : ℝ}, U.Germs τ side p.theta p.point A.jets.displacement radius →
          D ≤ (k : ℝ) ^ ε →
          (∀ i, ‖Y i - Z i‖ ≤ Real.exp (-x)) ∧
            PaidTablePair (A := A) (ι := ι) U p j y Y n (D * k)

set_option maxHeartbeats 400000 in
/-- Both readings of the actual table at any admissible depth, together
with the error in the nearby logarithm at the chosen sampling depth. -/
theorem eventually_sampled_paid_pair (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R) (hβ : q.β ≠ 0)
    (c T₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (small : ε < B.lower / 5)
    {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    {window : Set G.Mark} (comp : IsCompact window) :
    ∃ n : ℕ, ∀ᶠ k : ℕ in atTop,
      SampledPairAt B V T W h d m q b hR c T₀ ε r logs window n k := by
  obtain ⟨C, slot⟩ := sampled_slot_constant q.β θ T₀
  have one : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨N₀, n, limit, inverse, play⟩ :=
    uniform_playback V T W h d q b hR B c (one.trans slot.two) hε small
  refine ⟨n, ?_⟩
  filter_upwards [play, eventually_sampled_slot_bounds B P m (Nat.card V.α) r logs comp
    (zero_lt_one.trans hR) slot hβ] with k paid slots
  intro e s adm v hv S J A fixed
  subst V
  intro ι A₀ budget seed α anchor a f U side p hp K _ _ N _ β θ' M hb σ τ basis he
    L _ w l g X u t ht hu clock point x hx near y z Z Y mark j last hs radius D germs depth
  obtain ⟨base, hz, hw, time, close, bounds, timeBound, basisBound, points, rampBound⟩ :=
    slots e s adm v hv T W A ι rfl p hp M hb σ τ basis X u t ht hu clock point hx near mark
  have eq : τ q.β = A.jets.embedding (α q.β) := DFunLike.congr_fun he q.β
  have active := paid_table (A := A) (ι := ι) (q := q) (b := b) U p j y Y τ last limit inverse
    paid adm timeBound basisBound points rampBound bounds base (hz.trans eq) he hw time hs germs
  exact ⟨close, paid_table_pair (A := A) (ι := ι) U p j y Y (one.trans paid.two) active depth⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
