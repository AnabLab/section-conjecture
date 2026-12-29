import SectionConjecture.LogBound.PointRoots.Time
import SectionConjecture.LogBound.PointRoots.Slots
import SectionConjecture.LogBound.ReceiverPath.Physical
import SectionConjecture.LogBound.ReceiverSize.Bound

/-!
# Receiver run from the arithmetic values

Proof-OrdinaryRun §§1, 7 and 9.2. No endpoint roots over the
complex numbers are supplied separately.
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
  (P : PointRoots.Sample V.α (2 ^ G.len) σ l.z l.e l.g)
  (Q : PointRoots.Sample V.α (2 ^ G.len) σ r.z r.e r.g)
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
  (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ G.len)
  (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
  (t : M) (j : ℕ)
  (ht : r.z t ≠ 0) (hut : r.u ≠ t) (hj : 2 ^ G.len * j = (r.e t : ℕ))
  (hθ : ‖σ (ι θ)‖ < 1) (hzt : r.z t ^ (r.e t : ℕ) = σ (ι θ))
  (hg : 0 ≤ r.g)
  (same : l.Matches r) (matchPoint : P.value = Q.value)
  (H : ∀ i, Bill l.e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ G.len)) (P.f i))
  {n : ℕ} (ord : Fin n ≃ (parameters V T W hR sel anchor).model.Q) (D : ℕ+)
  (hh : (A.ordinaryBudget U D P.P hρ hk false l.u₀ l.u l.e l.positive).h (some p) σ ≤ l.g)

/-- Evaluate the two marked point tuples separately. Agreement of
the original values suffices to form the receiver run. -/
def evaluatedToward :
    ScalarRun.Toward ((parameters V T W hR sel anchor).layout (Request h d))
      G (A.physical.step false) A.physical.i :=
  let t₀ := U.atTime σ τ r.z t ht hzt
  A.receiverToward U l r σ τ P.P P.f hρ hk hN hν odd (P.roots τ) (Q.roots τ)
      t₀ t j rfl ht hut hj hθ hzt hg same ((P.matches_iff τ Q).mpr matchPoint)
      P.based H (P.evaluates τ) ord D hh

/-- Coordinate count, cutoff and the two logarithmic bounds for
`ReceiverSize.fits`. The size control is only on the common sample. -/
theorem evaluatedToward_bound {B₀ : ℝ}
    (h : ReceiverSize.Control (ι θ) l σ P.P (code B true R R k) B₀) :
    let w := A.evaluatedToward U l r σ τ P Q hρ hk hN hν odd t j ht hut hj hθ hzt hg
      same matchPoint H ord D hh
    w.q = n ∧ w.D = D ∧
      (∀ i, |log (ν (w.final.start i : ℂ))| ≤ B₀) ∧ |log (ν (w.u₀ : ℂ))| ≤ B₀ := by
  let t₀ := U.atTime σ τ r.z t ht hzt
  exact ⟨rfl, rfl, A.receiverToward_bound U l r σ τ P.P P.f hρ hk hN hν odd (P.roots τ) (Q.roots τ)
      t₀ t j rfl ht hut hj hθ hzt hg same ((P.matches_iff τ Q).mpr matchPoint)
      P.based H (P.evaluates τ) ord D hh h⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
