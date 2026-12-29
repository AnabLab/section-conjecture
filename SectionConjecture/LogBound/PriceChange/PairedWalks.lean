import SectionConjecture.LogBound.PriceChange.PairedEndpoints

/-!
# Two physical samples with one scalar depth threshold

Trwindow 316–352 and trcal 449–475. The ordinary and arc locations
can have different point coordinates and independent deep starts.
The two walks use the same physical table and split representative.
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
/-- The measured ordinary walk at the common location and the extended
walk at the displaced location. Only one Taylor estimate is needed at
each location. The same depth bound and price per step work for both. -/
theorem calendar_paired_walks {n : ℕ} (order : Fin n ≃ output V) {ε : ℝ} (he : 0 < ε) :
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
      ∀ v : ι → output V → ℂ,
      (∀ᶠ i in G.U, SameShutterConstants (v i) (u i none)) →
      (∀ᶠ i in G.U, ∀ j, ‖v i j‖ ≤ L * K.height i ^ 4) →
      (∀ᶠ i in G.U, ∀ j, j ≠ .inr 2 → ‖spin (v i j)‖ ≤
        exp (PhysicalTape.slotBudget V B (K.height i) C true j)) →
      (∀ᶠ i in G.U, ∃ α s, B.admits α s ∧ ‖spin (v i (.inr 2))‖ ≤ exp (-(K.height i ^ s))) →
      ∀ {a : Bool → ℝ}, (∀ b, 0 < a b) → ∀ X : ι → Bool → Shape.Lifts S₀ ℂ,
      (∀ᶠ i in G.U, TaylorEndpoint S₀ (K.height i) (a false) (w i (some false))
        (v i) (X i false)) →
      (∀ᶠ i in G.U, TaylorEndpoint S₀ (K.height i) (a true) (w i (some true))
        (u i (some true)) (X i true)) →
      let read := legEnds (calendarFlag (s := S₀) P E (fun i => w i none) v)
        (calendarFlag (s := S₀) P E (fun i => w i (some true)) (fun i => u i (some true)))
      let final := fun b => scalarModel (s := S₀) P E
        (legEnds v (fun i => u i (some true)) b) (fun i => X i b)
      (calendarFlag (s := S₀) P E 0 0).Represents (scalarOrigin S₀ P E) ∧
      (∀ b, read b = calendarPoint (final b) ∧ (read b).Represents (final b)) ∧
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in G.U, D ≤ K.height i ∧
        (∀ z : ℂ, exp (-(K.height i ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * K.height i)) →
          MeasuredWalk (s := S₀) order P E (δ * ((n + 1 : ℕ) : ℝ)) M
            (fun i => w i none) (fun _ => .inr 2) v i (deepLog (.inr 2) (v i) z)) ∧
        ∀ z : ℂ, exp (-(K.height i ^ 2)) ≤ ‖z‖ → ‖z‖ ≤ exp (-(D * K.height i)) →
          MeasuredRoute (s := S₀) order P E ε M w (.inr 2) (.inr 4) u i
            (deepLog (.inr 2) (u i none) z) := by
  intro δ
  have pos : 0 < δ := div_pos he (by positivity)
  have pay : 0 < δ * ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨E, control, walk⟩ := calendar_physical_walk q (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) B order pay
  rw [mul_div_cancel_right₀ _ (by positivity)] at control
  refine ⟨E, ?_⟩
  intro _ ι G K S N r η M L c C P fit room hm hL hC w u table size slots working
    v fixed height bounds low a ha X first last read final
  obtain ⟨split, eq⟩ := calendar_paired_endpoints q B P fit control room ha hC w u
    table size slots working v fixed height bounds low X first last
  have shutters := calendar_physical_shutters q B P fit control room hm hC w u
    table size slots working
  have ramp := table.mono fun _ h => OnShutter.ramp_code q B h
  obtain ⟨D₀, h₀, base⟩ := walk P fit room hm hL hC (fun i => w i none) v
    ramp height bounds low
  obtain ⟨D₁, _, arc⟩ := walk P fit room hm hL hC (fun i => w i none) (fun i => u i none)
    ramp (size.mono fun _ h => h none) (slots.mono fun _ h => h none) working
  refine ⟨split, eq, max D₀ D₁, h₀.trans (le_max_left ..), ?_⟩
  filter_upwards [base, arc, shutters] with i main path h
  have pos : 0 ≤ K.height i := zero_lt_two.le.trans (fit.two_le i)
  have cut {D : ℝ} (le : D ≤ max D₀ D₁) :
      exp (-(max D₀ D₁ * K.height i)) ≤ exp (-(D * K.height i)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right le pos))
  refine ⟨max_le main.1 path.1, ?_, ?_⟩
  · exact fun z lo up => main.2 z lo (up.trans (cut (le_max_left ..)))
  · intro z lo up
    exact measuredRoute_of_steps (s := S₀) order P w (.inr 2) (.inr 4) u i _
      (path.2 z lo (up.trans (cut (le_max_right ..)))) h.1 h.2

end SectionConjecture.LogBound.Coding.SmallColumns
