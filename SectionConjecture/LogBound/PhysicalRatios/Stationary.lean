import SectionConjecture.LogBound.PhysicalRatios.TableBounds
import SectionConjecture.LogBound.PhysicalRatios.Upper
import SectionConjecture.LogBound.Coding.FactorialCost

/-!
# Stationary parts for the physical ramp

Pocode 148–193 and Proof-OrdinaryRun §3. Use the collected
exponents of the actual transmission. Both changes admit the
ordinary formula with a perturbed time entry and the mixed
formula with a pure time monomial.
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

variable {o : Option Nat.Primes} {σ : K →+* completedAt o}

theorem pert (hk : 0 ≤ k) (s : Bool)
    (hf : ∀ j ≠ A.tape.rampIndex, Based (f j))
    (H : ∀ j ≠ A.tape.rampIndex, Bill e o σ ρ 0 (-10 * wild o N) (f j))
    (u : Shape.active S₀
      (A.tape.step s) A.tape.rampIndex) :
    Bill e o σ ρ 0 ((u.val A.tape.rampIndex : ℝ) *
      (envelope (s := S₀) A.tape.rampIndex (A.rates s) X σ +
        radEnvelope (s := S₀) A.tape.rampIndex (A.rates s) o N))
      (stationaryPart (s := S₀) (pertRoots (s := S₀) N A.tape.rampIndex var l X f) u) :=
  bill_stationaryPart_pert (s := S₀) N var l (A.nonneg hk s) (A.ratios s) X hf H u

theorem mixed (hk : 0 ≤ k) (s : Bool) (hlt : 0 ≤ lt) (hρ : 0 ≤ ρ)
    (hf : ∀ j ≠ A.tape.rampIndex, j ≠ A.tape.timeIndex → Based (f j))
    (H : ∀ j ≠ A.tape.rampIndex, j ≠ A.tape.timeIndex →
      Bill e o σ ρ 0 (-10 * wild o N) (f j))
    (u : Shape.active S₀
      (A.tape.step s) A.tape.rampIndex) :
    Bill e o σ ρ 0 ((u.val A.tape.rampIndex : ℝ) *
      (envelope (s := S₀) A.tape.rampIndex (A.rates s) (Function.update X A.tape.timeIndex 1) σ +
        radEnvelope (s := S₀) A.tape.rampIndex (A.rates s) o N))
      (stationaryPart (s := S₀)
        (mixedRoots (s := S₀) N A.tape.rampIndex var l X f A.tape.timeIndex t lt) u) :=
  mixed_upper (s := S₀) A.tape.time_ne_ramp hlt hρ (A.nonneg hk s) (A.ratios s)
    (fun _ _ _ => le_rfl) hf H u

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
