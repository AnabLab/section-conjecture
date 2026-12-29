import SectionConjecture.LogBound.PhysicalRatios.TableBounds
import SectionConjecture.LogBound.PhysicalRatios.Upper
import SectionConjecture.LogBound.Coding.FactorialCost

/-!
# The factorial slot at the chosen prime

Pocode 148–193 and Proof-OrdinaryRun §3. The two encodings have
one common lattice factorial. Its root may be a nonunit. The
nonnegative stationary exponents let us price this root at one on
both lists. Charge the pure logarithm separately.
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
open VolumeComparison Puiseux PadicSchanuel.FourierFrames PadicSchanuel.Polylogarithm
open ArcGates ScalarGates

variable (A : Table ι q b T W d hR sel v anchor a B m c k E x)
  {L : Type} [Fintype L] [DecidableEq L] [CharZero K]
  {e : L → ℕ+} {N : ℕ} [NeZero N] {ρ : L → ℝ}
  {var t : L} {l lt : ℤ}
  {X : (parameters V T W hR sel anchor).model.Q → K}
  {f : (parameters V T W hR sel anchor).model.Q → Puiseux L K}

local notation "S₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

/-- The factorial position is physical and retained through collection. -/
def factorialIndex : (parameters V T W hR sel anchor).model.Q :=
  A.tape.coord (.inr 5)

omit [CharZero K] in
theorem factorial_position : A.factorialIndex = Sum.inr (5 : Fin 6) := by
  rw [factorialIndex, A.coord]
  rfl

theorem common_factorial (B : Band) (k : ℝ) (R : ℕ) :
    (code B false R R k).H = (code B true R R k).H := rfl

variable {σ : K →+* completedAt (some p)}
  (hX : X A.factorialIndex ^ N = (code B true R R k).H)

/-- The upper bound omits the factorial factor only from the price. -/
def upper (X : (parameters V T W hR sel anchor).model.Q → K) :=
  Function.update X A.factorialIndex 1

include hX

omit [CharZero K] in
theorem dominated (σ : K →+* completedAt (some p)) (j) :
    ‖σ (X j)‖ ≤ ‖σ (A.upper X j)‖ := by
  by_cases hj : j = A.factorialIndex
  · subst j
    rw [upper, Function.update_self, map_one, norm_one]
    exact factorial_integral hX (NeZero.ne N) σ
  · rw [upper, Function.update_of_ne hj]

omit [CharZero K] [NeZero N] in
theorem factorial_offset (hN : ¬ p.val ∣ N) (D : ℕ) :
    pureCost (some p) N D 0 (log ‖σ (X A.factorialIndex)‖) ≤ (2 * D + 1) *
      (R * (code B true R R k).K * log (code B true R R k).K) :=
  factorial_pure_le hX hN σ D

theorem pert_at_place (hk : 0 ≤ k) (s : Bool) (hN : ¬ p.val ∣ N)
    (hf : ∀ j ≠ A.tape.rampIndex, Based (f j))
    (H : ∀ j ≠ A.tape.rampIndex, Bill e (some p) σ ρ 0 0 (f j))
    (u : Shape.active S₀
      (A.tape.step s) A.tape.rampIndex) :
    Bill e (some p) σ ρ 0 ((u.val A.tape.rampIndex : ℝ) *
      envelope (s := S₀) A.tape.rampIndex (A.rates s) (A.upper X) σ)
      (stationaryPart (s := S₀) (pertRoots (s := S₀) N A.tape.rampIndex var l X f) u) := by
  have hw := LocalEstimates.Facet.wild_coprime hN
  have h := pert_upper (s := S₀) (c := A.tape.step s)
    (var := var) (k := l) (N := N) (A.nonneg hk s) (A.ratios s)
    (fun j _ => A.dominated hX σ j) hf (by simpa only [hw, mul_zero] using H) u
  simpa [radEnvelope, infinity_of_wild hw] using h

theorem mixed_at_place (hk : 0 ≤ k) (s : Bool) (hN : ¬ p.val ∣ N)
    (hlt : 0 ≤ lt) (hρ : 0 ≤ ρ)
    (hf : ∀ j ≠ A.tape.rampIndex, j ≠ A.tape.timeIndex → Based (f j))
    (H : ∀ j ≠ A.tape.rampIndex, j ≠ A.tape.timeIndex → Bill e (some p) σ ρ 0 0 (f j))
    (u : Shape.active S₀
      (A.tape.step s) A.tape.rampIndex) :
    Bill e (some p) σ ρ 0 ((u.val A.tape.rampIndex : ℝ) *
      envelope (s := S₀) A.tape.rampIndex (A.rates s)
        (Function.update (A.upper X) A.tape.timeIndex 1) σ)
      (stationaryPart (s := S₀)
        (mixedRoots (s := S₀) N A.tape.rampIndex var l X f A.tape.timeIndex t lt) u) := by
  have hw := LocalEstimates.Facet.wild_coprime hN
  have h := mixed_upper (s := S₀) (c := A.tape.step s)
    (var := var) (k := l) (t := t) (N := N) A.tape.time_ne_ramp hlt hρ
    (A.nonneg hk s) (A.ratios s) (fun j _ _ => A.dominated hX σ j) hf
    (by simpa only [hw, mul_zero] using H) u
  simpa [radEnvelope, infinity_of_wild hw] using h

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
