import SectionConjecture.LogBound.PriceChange.MarkedShutter
import SectionConjecture.LogBound.CorrectionSlots.SlotBudgetValues
import SectionConjecture.LogBound.JointPlan.Centres.SampledPlaybackJets

/-!
# Scalar walk bounds from the physical Taylor samples

Trwindow 316–352 and fxgrid 173–179. Reuse the four slot estimates
and the chosen logarithms of each sample. The two ramps are allowed
to have different admissible prices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction TorusExpansion
open Schanuel MovingFlags Growth PriceChange ScalarSteps
open scoped Classical

variable {V : FI} {R k : ℕ} {B : Band} {C : ℝ}

/-- The logarithm and the four estimates used to compare one Taylor table. -/
structure WalkSample (B : Band) (R k : ℕ) (C : ℝ) (y : output V → ℂˣ)
    (Y : output V → ℂ) : Prop where
  jets : PhysicalJetBounds R k y Y
  time : ‖(y (.inr 0)).val‖ ≤ exp C
  basis : ‖(y (.inl (.inr ()))).val‖ ≤ exp C
  points : ∀ i, ‖(y (.inl (.inl i))).val‖ ≤ exp (C * (k : ℝ) ^ (B.α + 10 * B.upper))
  ramp : ∃ α s, B.admits α s ∧ ‖(y (.inr 2)).val‖ ≤ exp (-((k : ℝ) ^ s))

/-- The non-ramp slots of a sample at either setting fit the full
budget, and the ramp price passes to the chosen logarithm. -/
theorem WalkSample.bounds {L : Type} [Field L] [CharZero L] {N D : ℕ} [NeZero N]
    {β θ' : L} (M : ShutterRoots.Marking N D (code B true R R k) β θ')
    (hb : β ≠ 0) (σ : L →+* ℂ) {X : V.α → ℂˣ} {u t : ℂˣ} {side : Bool} {Y : output V → ℂ}
    (sample : WalkSample B R k C (terminalValues side (M.values hb σ X u t)) Y)
    (hC : 1 ≤ C) (hJ : ((code B true R R k).H : ℝ) ≤ exp ((k : ℝ) ^ (5 * B.upper))) :
    (∀ j, j ≠ .inr 2 → ‖spin (Y j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) ∧
    ∃ α s, B.admits α s ∧ ‖spin (Y (.inr 2))‖ ≤ exp (-((k : ℝ) ^ s)) := by
  obtain ⟨base, _, shutter, _⟩ := marking_terminal_slots side M hb σ X u t
  have slots := (PhysicalTape.slotBudget_values (B := B) (k := (k : ℝ)) base hC
    shutter sample.time sample.basis sample.points hJ).1
  constructor
  · intro j hj
    rw [← Function.comp_apply (f := spin) (g := Y), sample.jets.spin_eq]
    exact slots j hj
  · rw [← Function.comp_apply (f := spin) (g := Y), sample.jets.spin_eq]
    exact sample.ramp

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

variable {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
  {v : Fin h → V.α} {a m : ℕ} {c : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)
  {L : Type} [Field L] [CharZero L] {N : ℕ} [NeZero N] {β θ' : L}
  (M : ShutterRoots.Marking N (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k) β θ')
  (e : F →ₐ[ℚ] ℂ) (hb : β ≠ 0) (σ : L →+* ℂ) {X : V.α → ℂˣ} {u t : ℂˣ}
  {Y : output V → ℂ}

set_option maxHeartbeats 400000 in
/-- Use both physical Taylor samples on the same table. Only the stationary
entries come from the common marking. All logarithms at the two Taylor
targets are exactly those of the given samples. -/
theorem marked_walk_inputs {X₀ : V.α → ℂˣ} {u₀ t₀ : ℂˣ} {Z : output V → ℂ}
    (hk : 2 ≤ (k : ℝ)) (hC : 1 ≤ C) (hCk : C ≤ (k : ℝ) ^ 2)
    (hJ : ((code B true R R k).H : ℝ) ≤ exp ((k : ℝ) ^ (5 * B.upper)))
    (basis : σ β = e q.β)
    (ordinary : WalkSample B R k C (terminalValues false (M.values hb σ X₀ u₀ t₀)) Z)
    (arc : WalkSample B R k C (terminalValues true (M.values hb σ X u t)) Y)
    (lo : exp (-((k : ℝ) ^ 2)) ≤ ‖1 + e θ - (t ^ N).val‖)
    (hi : ‖1 + e θ - (t ^ N).val‖ ≤ exp C) :
    let U := shutterLogs (e θ) Y
    OnShutter q B c k A.physical.stage U ∧
    (∀ l j, ‖U l j‖ ≤ (k : ℝ) ^ 4) ∧
    (∀ l j, j ≠ .inr 2 → ‖spin (U l j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) ∧
    (∃ α s, B.admits α s ∧ ‖spin (U none (.inr 2))‖ ≤ exp (-((k : ℝ) ^ s))) ∧
    SameShutterConstants Z (U none) ∧
    (∀ j, ‖Z j‖ ≤ (k : ℝ) ^ 4) ∧
    (∀ j, j ≠ .inr 2 → ‖spin (Z j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) ∧
    ∃ α s, B.admits α s ∧ ‖spin (Z (.inr 2))‖ ≤ exp (-((k : ℝ) ^ s)) := by
  intro U
  have clock : spin (Y (.inr 0)) = (t ^ N).val := congrFun arc.jets.spin_eq _
  have mid : middleValue (e θ) Y = 1 + e θ - (t ^ N).val := by rw [middleValue, clock]
  rw [← mid] at lo hi
  have hm := norm_pos_iff.mp ((exp_pos _).trans_le lo)
  obtain ⟨slots, small⟩ := arc.bounds M hb σ hC hJ
  obtain ⟨height, budget⟩ := shutterLogs_budget hk hC hCk arc.jets.log_norm slots lo hi
  refine ⟨onShutter_of_marking q B A M e hb σ basis arc.jets.spin_eq hm, height, budget, ?_,
    same_constants_of_terminals B M e hb σ ordinary.jets.spin_eq arc.jets.spin_eq, ?_,
    ordinary.bounds M hb σ hC hJ⟩
  · dsimp only [U]
    rw [shutterLogs_fixed _ _ _ _ (fun h => (by decide : (2 : Fin 6) ≠ 4) (Sum.inr.inj h))]
    exact small
  · intro j
    refine (norm_le_pi_norm Z j).trans (ordinary.jets.log_norm.trans ?_)
    have : 4 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 4)]

end SectionConjecture.LogBound.Coding.SmallColumns
