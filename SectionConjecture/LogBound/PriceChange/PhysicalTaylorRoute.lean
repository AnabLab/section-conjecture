import SectionConjecture.LogBound.PriceChange.PhysicalEndpoints

/-!
# The scalar route from the split origin to both Taylor flags

Trwindow 316–352. The depth threshold is chosen once. For every allowed
starting point the ordinary walk and its two-step extension share the
same representatives. The separate shutter transport goes from the
shared Taylor flag to the arc Taylor flag via the measured middle point.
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

variable {F : Type} [Field F] [NumberField F] {V : FI} {θ : F} {p : Nat.Primes}
  {R h : ℕ} (q : Pair V p θ R) {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel : Fin h → V.α} {anchor : Fin h} (B : Band)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

set_option maxHeartbeats 400000 in
/-- Use the two exact Taylor models at the outer vertices of the paid
shutter path. They are also the endpoints of the ordinary and extended
walks with the same starting depth and the same measurement exponent. -/
theorem calendar_physical_taylor_route {n : ℕ} (order : Fin n ≃ output V) {ε : ℝ} (he : 0 < ε) :
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {G : ScaledFamily ι}
      {K S : LogScale G.U} {N r : ℕ} {η M L c C : ℝ} (P : Measurement G K S N r η),
      MatrixModels.Fits G K N r → 10 * E + 10 * (Shape.R S₀) ≤ N →
      0 ≤ M → 1 ≤ L → 1 ≤ C →
      ∀ (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ),
      (∀ᶠ i in G.U, OnShutter q B c (K.height i) (w i) (u i)) →
      (∀ᶠ i in G.U, ∀ t j, ‖u i t j‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in G.U, ∀ t j, j ≠ .inr 2 → ‖spin (u i t j)‖ ≤
        exp (PhysicalTape.slotBudget V B (K.height i) C true j)) →
      (∀ᶠ i in G.U, ∃ α s, B.admits α s ∧ ‖spin (u i none (.inr 2))‖ ≤ exp (-(K.height i ^ s))) →
      ∀ {a : ℝ}, 0 < a → ∀ X : ι → Bool → Shape.Lifts S₀ ℂ,
      (∀ᶠ i in G.U, ∀ b, TaylorEndpoint S₀ (K.height i) a (w i (some b))
        (u i (shutterTarget b)) (X i b)) →
      let read := fun t => calendarFlag (s := S₀) P E (fun i => w i t) (fun i => u i t)
      let final := fun b => scalarModel (s := S₀) P E
        (fun i => u i (shutterTarget b)) (fun i => X i b)
      (calendarFlag (s := S₀) P E 0 0).Represents (scalarOrigin S₀ P E) ∧
      (∀ b, read (shutterTarget b) = calendarPoint (final b) ∧
        (read (shutterTarget b)).Represents (final b)) ∧
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in G.U, D ≤ K.height i ∧
        (∀ z : ℂ, exp (-(K.height i ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * K.height i)) →
          MeasuredRoute (s := S₀) order P E ε M w (.inr 2) (.inr 4) u i
            (deepLog (.inr 2) (u i none) z)) ∧
        PaidCalendarPath (s := S₀) (n := 1) (K.height i) (2 * δ) M
          ![w i (some true), w i (some false)] (fun _ => .inr 4)
          (twoLegs (u i none) (u i (some false)) (u i (some true)))
          (twoLegs (calendarPoint (final false) i) (read (some false) i)
            (calendarPoint (final true) i)) := by
  intro δ
  have pos : 0 < δ := div_pos he (by positivity)
  have pay : 0 < δ * ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨E, control, walk⟩ := calendar_physical_walk q (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) B order pay
  rw [mul_div_cancel_right₀ _ (by positivity)] at control
  refine ⟨E, ?_⟩
  intro _ ι G K S N r η M L c C P fit room hm hL hC w u table size slots working
  intro a ha X ends read final
  obtain ⟨split, eq⟩ := calendar_physical_endpoints q B P fit control room ha hC w u
    table size slots working X ends
  refine ⟨split, eq, ?_⟩
  have shutters := calendar_physical_shutters q B P fit control room hm hC w u
    table size slots working
  obtain ⟨D, large, prefixPay⟩ := walk P fit room hm hL hC (fun i => w i none) (fun i => u i none)
    (table.mono fun _ h => OnShutter.ramp_code q B h) (size.mono fun _ h => h none)
    (slots.mono fun _ h => h none) working
  refine ⟨D, large, ?_⟩
  filter_upwards [prefixPay, shutters] with i hi h
  refine ⟨hi.1, ?_, ?_⟩
  · intro z lo up
    exact measuredRoute_of_steps (s := S₀) order P w (.inr 2) (.inr 4) u i _
      (hi.2 z lo up) h.1 h.2
  · have eq₀ : read none = calendarPoint (final false) := (eq false).1
    have eq₁ : read (some true) = calendarPoint (final true) := (eq true).1
    rw [← eq₀, ← eq₁]
    intro laws g
    exact paid_two_legs h.1 h.2 g

end SectionConjecture.LogBound.Coding.SmallColumns
