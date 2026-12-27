import SectionConjecture.LogBound.ReceiverRamp.Specialize
import SectionConjecture.LogBound.ReceiverRamp.Slots
import SectionConjecture.LogBound.ReceiverRamp.Middle
import SectionConjecture.LogBound.ReceiverRamp.Bounds
import SectionConjecture.LogBound.ReceiverRamp.Common
import SectionConjecture.LogBound.ReceiverRamp.Toward
import SectionConjecture.LogBound.InitialMotions.Units

/-!
# The receiver run on the actual physical tape

Proof-OrdinaryRun §§1, 7, 9.2 and Proof-ScalarJunction. Use
the list of visits in the given order before the shared step.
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
open ShutterRoots TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue ReceiverRamp
open InitialMotions MarkedWires EndpointFlags TerminalFrames
variable [HasFullValueGroup] [CharZero K] [NumberField K] {G : Region}
  (U : ShutterRoots.Marking (2 ^ G.len) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
  {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  (l : ReceiverRamp.Ramp L p (2 ^ G.len)) (r : ReceiverRamp.Ramp M p (2 ^ G.len))
  (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  (P : V.α → K) (f : V.α → Puiseux L K)
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
  (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (Y Y' : V.α → ℂˣ) (t₀ : ℂˣ) (t : M) (j : ℕ)
  (ht₀ : τ (σ U.time) = t₀)
  (ht : r.z t ≠ 0) (hut : r.u ≠ t) (hj : 2 ^ G.len * j = (r.e t : ℕ))
  (hθ : ‖σ (ι θ)‖ < 1) (hzt : r.z t ^ (r.e t : ℕ) = σ (ι θ))
  (hg : 0 ≤ r.g)
  (same : l.Matches r) (hP : ∀ i, Y i ^ 2 ^ G.len = Y' i ^ 2 ^ G.len)
  (hf : ∀ i, Based (f i))
  (H : ∀ i, Bill l.e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ G.len)) (f i))
  (hY : ∀ i, τ (σ (P i) * eval σ l.z (radical (2 ^ G.len) (f i) : Puiseux L K)) = Y i)
  {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
  (hh : (A.ordinaryBudget U D P hρ hk false l.u₀ l.u l.e l.positive).h (some p) σ ≤ l.g)

/-- The marked scalar run at the receiver. Both ramps use the
ordinary code. Only the arc run crosses the two shutters. The
common price provides both ramp inequalities, and the integral
shutter terms provide all three terminal inequalities. -/
def receiverToward :
    ScalarRun.Toward ((parameters V T W hR sel anchor).layout (Request h d))
      G (A.physical.step false) A.physical.i := by
  let ψ := τ.comp σ
  let hβ := basis_ne q ι σ
  let t' := slotRoot r.z τ t ht j
  let B₁ := A.rampRoute U hβ ψ Y (l.deep τ) (l.last τ) t₀
  let A₁ := A.rampRoute U hβ ψ Y' (r.deep τ) (r.last τ) t'
  have ht' : t₀ ^ 2 ^ G.len = t' ^ 2 ^ G.len :=
    U.same_time (e := r.e) σ τ ht₀ ht hj hzt
  have he := U.same_values hβ ψ hP (l.last_eq r τ same) ht'
  have h₀ := U.same_values hβ ψ hP (l.deep_eq r τ same) ht'
  have hp := A.small_commonRamp U D P f hρ σ l.z τ hk l.positive l.hj₀ l.hj
    hN hν hf H hh l.strict l.hu₀ l.hu t₀ ht₀ Y hY
  have hq := A.shutter_bounds U σ r.z τ (m₀ := j) hut r.hj hN hν odd Y' r.hu ht hg r.strict
  have hr : U.ρ ≠ 0 := by
    intro heq
    have hru := ShutterPairs.middle_norm hθ U.mid
    rw [heq, map_zero, norm_zero] at hru
    exact zero_ne_one hru
  let u := ReceiverRamp.middle (e := r.e) σ r.z τ hr U.mid hN hθ hzt hg r.strict
  exact ReceiverRamp.toward ((parameters V T W hR sel anchor).layout (Request h d))
    G B₁ A₁ he (congrFun h₀ A.physical.rampIndex) rfl A.physical.commonCode
    (A.physical.step false) (A.physical.step true) u.val u.property.1 odd
    (by rw [A.shutter_position]; exact U.shutter hβ ψ Y' (r.last τ) t')
    hp.1 hp.2 hq.1 (hq.2 false) (hq.2 true) ord D

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
