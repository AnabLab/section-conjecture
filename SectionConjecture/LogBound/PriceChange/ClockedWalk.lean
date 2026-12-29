import SectionConjecture.LogBound.PriceChange.SampledWalk

/-!
# Common cutoffs for the clocked readings

Trwindow 316–352. After fixing the slot budget we can fix a time
neighbourhood and let the scale grow. This leaves both samples free.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence Arith Groups PeriodBounds MarkedSystems
open PadicSchanuel Encoding EncodingParameters Filter Scales Coding PriceBounds MovingGates.Radial
open OutputJets Components FactorialColumns ScalarSteps Polylogarithm
open OAI.NumberTheory.RankCircuits.EC TorusExpansion

variable {F : Type} [Field F] [NumberField F] {P : Nat.Primes} {θ : F} {R : ℕ}

open MarkedWindows

/-- The uniform estimates for the two readings of one marked table. -/
structure ClockedWalkAt (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (c T₀ ε C : ℝ) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    (window : Set G.Mark) (k : ℕ) : Prop where
  two : 2 ≤ (k : ℝ)
  one : 1 ≤ C
  large : C ≤ (k : ℝ) ^ 2
  factorial : ((code B true R R k).H : ℝ) ≤ Real.exp ((k : ℝ) ^ (5 * B.upper))
  middle : ∀ (τ : F →ₐ[ℚ] ℂ) (t : ℂ), t = τ θ ∨ ‖t‖ ≤ Real.exp (-C) →
    Real.exp (-((k : ℝ) ^ 2)) ≤ ‖1 + τ θ - t‖ ∧ ‖1 + τ θ - t‖ ≤ Real.exp C
  sample : SampledWalkAt B V T W h d m q b hR c T₀ ε C r logs window k

/-- Every sufficiently large constant works. The logarithm continuation
and the intermediate shutter estimate use the same constant. -/
theorem eventually_clocked_walk (B : Band) (V T W : FI) (h d m : ℕ)
    (q : Coding.OutputJets.Pair V P θ R) (b : Polynomials V q.β R) (hR : 1 < R)
    (hβ : q.β ≠ 0) (hθ : 1 + θ ≠ 0) (c T₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (small : ε < B.lower / 5) {G H : Hall} (r : Pass G H) (logs : Fin h → C(H.Mark, ℂ))
    {window : Set G.Mark} (comp : IsCompact window) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
      ClockedWalkAt B V T W h d m q b hR c T₀ ε C r logs window k := by
  obtain ⟨D, slot⟩ := sampled_slot_constant q.β θ T₀
  filter_upwards [eventually_ge_atTop D, SmallColumns.eventually_middle_cost hθ] with C hC mid
  have up := Real.exp_le_exp.mpr hC
  have cost : SampledSlotLimit q.β θ T₀ C :=
    ⟨slot.two.trans hC, slot.arc.trans up, fun τ => (slot.basis τ).trans up,
      fun τ => ⟨(slot.common τ).1.trans up, (slot.common τ).2.trans up⟩⟩
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
    hn.eventually ((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually_ge_atTop C),
    hn.eventually (PhysicalTape.eventually_factorial_slot B R (zero_lt_one.trans hR)),
    eventually_sampled_walk B V T W h d m q b hR hβ c cost hε small r logs comp]
    with k hk large fac samp
  refine ⟨hk, one_le_two.trans cost.two, large, fac, ?_, samp⟩
  intro τ t ht
  obtain ⟨lo, hi⟩ := mid τ t ht
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg large)).trans lo, hi⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction TorusExpansion
open Schanuel MovingFlags Growth PriceChange ScalarSteps
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

/-- The bounds and identifications used by the paired scalar walks,
with both Taylor targets at the prescribed logarithms. -/
structure PairedInputs (c C k ε : ℝ) (w : Option Bool → Shape.Code S₀)
    (u : Option Bool → output V → ℂ) (v : output V → ℂ)
    (X₀ X₁ : Shape.Lifts S₀ ℂ) : Prop where
  table : OnShutter q B c k w u
  height : ∀ t j, ‖u t j‖ ≤ k ^ 4
  slots : ∀ t j, j ≠ .inr 2 → ‖spin (u t j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)
  ramp : ∃ α s, B.admits α s ∧ ‖spin (u none (.inr 2))‖ ≤ exp (-(k ^ s))
  fixed : SameShutterConstants v (u none)
  ordinaryHeight : ∀ j, ‖v j‖ ≤ k ^ 4
  ordinarySlots : ∀ j, j ≠ .inr 2 → ‖spin (v j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)
  ordinaryRamp : ∃ α s, B.admits α s ∧ ‖spin (v (.inr 2))‖ ≤ exp (-(k ^ s))
  first : TaylorEndpoint S₀ k ε (w (some false)) v X₀
  last : TaylorEndpoint S₀ k ε (w (some true)) (u (some true)) X₁

end SectionConjecture.LogBound.Coding.SmallColumns
