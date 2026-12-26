import SectionConjecture.LogBound.ReceiverSize.Counts
import SectionConjecture.LogBound.ReceiverSize.Depth
import SectionConjecture.LogBound.ReceiverSize.Exact

/-!
# The receiver estimate for the ordered cloud

Proof-OrdinaryRun §§7 and 9.2. Apply the bounds for the
common marking to the actual ordered run, including its initial value.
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

/-- The two estimates needed at one index in `ReceiverSize.fits`.
The constant can be chosen before the coefficient extensions by
`ReceiverSize.fixed_of_radii`. -/
theorem receiverToward_bound {M₀ : ℝ}
    (H₀ : ReceiverSize.Control (ι θ) l σ P (code B true R R k) M₀) :
    let w := A.receiverToward U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
    (∀ i, |log (ν (w.final.start i : ℂ))| ≤ M₀) ∧ |log (ν (w.u₀ : ℂ))| ≤ M₀ := by
  have h := A.receiverToward_norm U l r σ τ P f hρ hk hN hν odd Y Y' t₀ t j ht₀ ht hut hj
      hθ hzt hg same hP hf H hY ord D hh
  constructor
  · intro i
    rw [h.1 i]
    exact H₀.bound i
  · rw [h.2]
    exact H₀.deep

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
