import SectionConjecture.LogBound.ShutterMonomials.ActiveSeries

/-!
# The two shutter lists at the chosen place

Pocode 148–193 and Proof-UniversalPrices §3. The chosen time and
ramp powers give the two active letters. The four fixed letters
are evaluated in the same field for both corrections.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
open Equations.Jet Polylogarithm

variable (A : Table ι q b T W d hR sel v anchor a B m c k E x)

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

open VolumeComparison Puiseux ArcGates ShutterMonomials
variable {L : Type} [DecidableEq L] (X : Fin 4 → K) {u t : L} {j m₀ N : ℕ} {e : L → ℕ+}

open OAI.NumberTheory.Transcendence.PolyAction (monoEval)

variable [Fintype L] (s : Bool) (w : A.shutterType s)

/-- The exact monomial equality required at either step of the
composite arc. There is no condition on the unused point letters. -/
theorem shutter_eval {Z : Type} [NormedField Z] (σ : K →+* Z) (z : L → Z)
    (τ : Z →+* ℂ) (y : output V → ℂ)
    (hx : ∀ i, τ (σ (X i)) = y (ShutterMonomials.fixed V i))
    (hu : τ (z u ^ j) = y (.inr 2)) (ht : τ (z t ^ m₀) = y (.inr 0)) :
    τ (Puiseux.eval σ z (A.shutterSeries X s w u t j m₀)) =
      monoEval w.val (Function.update y A.physical.i 1) := by
  rw [A.shutter_position]
  exact matches_eval X σ z τ y w.val (A.no_point s w) hx hu ht

variable {v₀ : Option Nat.Primes} (σ : K →+* completedAt v₀) {h₀ : L → ℝ}

/-- Charge the four stationary powers to the same positive envelope. -/
theorem shutter_bill (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (hh : 0 ≤ h₀) :
    Bill e v₀ σ h₀ 0 (rampDeg e u (axes (V := V) u t j m₀ w.val) *
      (positiveEnvelope (prices N (A.rates true)) X σ - h₀ u))
      (A.shutterSeries X s w u t j m₀) :=
  ShutterMonomials.bill X σ hut hj w.val (A.all_ratios s w) hh

theorem shutter_integral (hut : u ≠ t) (hj : N * j = (e u : ℕ)) (hh : 0 ≤ h₀)
    (hx : ∀ i, ‖σ (X i)‖ ≤ 1) :
    Bill e v₀ σ h₀ 0 (rampDeg e u (axes (V := V) u t j m₀ w.val) * (0 - h₀ u))
      (A.shutterSeries X s w u t j m₀) :=
  bill_integral X σ hut hj w.val (A.all_ratios s w) hh hx

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
