import SectionConjecture.LogBound.ShutterMonomials.ShutterPrice
import SectionConjecture.LogBound.CorrectionSlots.Norms

/-!
# Series for both physical shutter changes

Pocode 148–193 and Proof-UniversalPrices §3. Each change reads
the same four stationary letters. Bound them at both steps by the
rates of the entire tape.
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

theorem ramp_position : A.physical.rampIndex = Sum.inr 2 := by
  rw [PhysicalTape.rampIndex, A.physical_coord]
  rfl

theorem shutter_position : A.physical.i = Sum.inr 4 := by
  rw [PhysicalTape.i, A.physical_coord]
  rfl

/-- The same majorant is available for both steps. -/
theorem step_rates (s : Bool) : A.rates s ≤ A.rates true := by
  cases s with
  | true => exact le_rfl
  | false =>
    intro i
    change max (max _ _) _ ≤ max (max _ _) _
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _))

/-- Active monomials of the given shutter change. -/
abbrev shutterType (s : Bool) := Shape.active S₀ (A.physical.step s) A.physical.i

variable (s : Bool) (w : A.shutterType s)

/-- The shutter-free part of the actual active exponent vector. -/
def shutterSeries (u t : L) (j m₀ : ℕ) : Puiseux L K :=
  series (V := V) X u t j m₀ w.val

theorem ramp_positive : 0 < w.val (.inr 2) := by
  have h := (A.shutter_ratios s w).1
  rwa [A.ramp_position] at h

theorem all_ratios (i : output V) :
    (w.val i : ℝ) ≤ (w.val (.inr 2) : ℝ) * A.rates true i := by
  have h := (A.shutter_ratios s w).2.2 i
  rw [A.ramp_position] at h
  exact h.trans (mul_le_mul_of_nonneg_left (A.step_rates s i) (Nat.cast_nonneg _))

theorem shutter_based (hut : u ≠ t) (hj : N * j = (e u : ℕ)) :
    Based (A.shutterSeries X s w u t j m₀) :=
  based (V := V) X hut hj (A.ramp_positive s w)

theorem shutter_lower (hut : u ≠ t) (hj : N * j = (e u : ℕ)) :
    1 / (N : ℝ) ≤ rampDeg e u (axes (V := V) u t j m₀ w.val) :=
  degree_lower hut hj (A.ramp_positive s w)

theorem shutter_degree (hut : u ≠ t) (hj : N * j = (e u : ℕ)) :
    (w.val A.physical.i : ℝ) ≤
      rampDeg e u (axes (V := V) u t j m₀ w.val) * ((N : ℝ) * A.rates true (.inr 4)) := by
  rw [A.shutter_position]
  exact cost_ratio hut hj w.val (A.all_ratios s w (.inr 4))

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
