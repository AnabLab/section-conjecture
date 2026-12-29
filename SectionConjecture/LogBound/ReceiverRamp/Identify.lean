import SectionConjecture.LogBound.ReceiverRamp.PhysicalRun
import SectionConjecture.LogBound.ReceiverRamp.Steps

/-!
# The receiver's steps and the actual two markings

Proof-OrdinaryRun §§1 and 9. Record the cutoffs, codes and
point roots for the identification of the two products.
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

/-- The labels of the run and of its terminal motions are on the
original prescribed codes. In particular the ordinary part has one
step per coordinate followed by a single ramp step. -/
theorem receiverToward_steps :
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    w.c = A.physical.commonCode ∧ w.a₀ = A.physical.rampIndex ∧
    w.final.second = A.physical.step true ∧ w.run.n = n + 1 ∧
    (∀ i : Fin n, w.run.axis i = ord i ∧ w.run.code i = 0 ∧ w.run.D i = 1) ∧
    w.run.axis n = A.physical.rampIndex ∧ w.run.code n = A.physical.commonCode ∧
      w.run.D n = D := by
  let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
  exact ⟨rfl, rfl, rfl, rfl, pure_step w, last_step w⟩

/-- Both physical markings survive the junction. In particular the
common list can supply its own time and point roots. -/
theorem receiverToward_roots :
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    let ψ := τ.comp σ
    let hβ := basis_ne q ι σ
    w.ρ₁ = l.deep τ ∧ w.ρ₂ = r.deep τ ∧
      w.common.r = U.letters hβ ψ Y (l.last τ) t₀ ∧
      w.final.reference.left.r = U.letters hβ ψ Y' (r.last τ) (slotRoot r.z τ t ht j) := by
  exact ⟨A.rampRoute_left U _ _ Y (l.deep τ) (l.last τ) t₀,
    A.rampRoute_left U _ _ Y' (r.deep τ) (r.last τ) (slotRoot r.z τ t ht j), rfl, rfl⟩

/-- The middle endpoint supplied to the receiver keeps exactly the
root obtained by evaluating the arc series. -/
theorem receiverToward_middle (hr : U.ρ ≠ 0) :
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    τ (eval σ r.z ((midCentre r.e t (2 ^ G.len) (ι θ) U.ρ hr).root : Puiseux M K)) =
      w.final.middle.r A.physical.i := by
  let u := ReceiverRamp.middle (e := r.e) σ r.z τ hr U.mid hN hθ hzt hg r.strict
  let a := U.endpoint (basis_ne q ι σ) (τ.comp σ) Y' (r.last τ) (slotRoot r.z τ t ht j)
  exact u.property.2.trans (congrArg Units.val
    (middleRoute_right_r_self (S := S₀) a A.physical.i u.val u.property.1).symm)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
