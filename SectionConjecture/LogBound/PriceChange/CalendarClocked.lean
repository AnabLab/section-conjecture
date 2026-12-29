import SectionConjecture.LogBound.PriceChange.ClockedWalk
import SectionConjecture.LogBound.PriceChange.PairedWalks

/-!
# Measured walks of a family of clocked samples

Trwindow 316–352 and trcal 449–475. Supply the two Taylor endpoints
at the same precision and use the height bounds from continuation.
A single depth works simultaneously for the two deep starts.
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
/-- From the inputs at the two samples to the actual measured walks.
The representative at each endpoint uses the corresponding Taylor
model and the two depth tests may use independent ramp values. -/
theorem calendar_clocked_walks {n : ℕ} (order : Fin n ≃ output V) {ε : ℝ} (he : 0 < ε) :
    let δ := ε / ((n + 3 : ℕ) : ℝ)
    ∃ E : ℕ, ∀ [Schanuel.StateSpace.Facts] {ι : Type} {G : ScaledFamily ι}
      {K S : LogScale G.U} {N r : ℕ} {η M c C a : ℝ} (P : Measurement G K S N r η),
      MatrixModels.Fits G K N r → 10 * E + 10 * (Shape.R S₀) ≤ N →
      0 ≤ M → 1 ≤ C → 0 < a →
      ∀ (w : ι → Option Bool → Shape.Code S₀) (u : ι → Option Bool → output V → ℂ)
        (v : ι → output V → ℂ) (X : ι → Bool → Shape.Lifts S₀ ℂ),
      (∀ᶠ i in G.U, PairedInputs q B c C (K.height i) a (w i) (u i) (v i)
        (X i false) (X i true)) →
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
  obtain ⟨E, walks⟩ := calendar_paired_walks q (T := T) (W := W) (d := d)
    (hR := hR) (sel := sel) (anchor := anchor) B order he
  refine ⟨E, ?_⟩
  intro _ ι G K S N r η M c C a P fit room hm hc ha w u v X data
  exact walks P fit room hm (le_refl 1) hc w u (data.mono fun _ h => h.table)
    (data.mono fun _ h t j => by simpa only [one_mul] using h.height t j)
    (data.mono fun _ h => h.slots) (data.mono fun _ h => h.ramp) v
    (data.mono fun _ h => h.fixed)
    (data.mono fun _ h j => by simpa only [one_mul] using h.ordinaryHeight j)
    (data.mono fun _ h => h.ordinarySlots) (data.mono fun _ h => h.ordinaryRamp)
    (a := fun _ => a) (fun _ => ha) X (data.mono fun _ h => h.first) (data.mono fun _ h => h.last)

end SectionConjecture.LogBound.Coding.SmallColumns
