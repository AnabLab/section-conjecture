import SectionConjecture.LogBound.ReceiverRamp.Small
import SectionConjecture.LogBound.SharedRamp.Price

/-!
# From the common ramp to the receiver inequalities

Proof-OrdinaryRun §6. The slope and the evaluations are those
of the actual common gate.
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
variable [CharZero K] {b₀ : ℕ}
  (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
    (code B true R R k) (ι q.β) (ι θ))
open ScalarGates FullRows ShutterPairs
open Equiv (Perm)
variable {L : Type} [Fintype L] [DecidableEq L]
  {u₀ u t : L} {j m₀ : ℕ}
  (D : ℕ)
  (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
  [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable [HasFullValueGroup] {g : L → ℝ}
  (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

open ReceiverRamp

/-- Both smallness assertions needed by the receiver run, at the
physical ramp values of the common calculation. -/
theorem small_commonRamp (hk : 0 ≤ k) (hj : 0 < (j : ℤ))
    (hj₀ : 2 ^ b₀ * j = (e u₀ : ℕ)) (hj₁ : 2 ^ b₀ * j = (e u : ℕ))
    (hN : ¬ p.val ∣ 2 ^ b₀) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hf : ∀ i, Based (f i))
    (H : ∀ i, Bill e (some p) σ (ρ (some p) σ) 0 (-10 * wild (some p) (2 ^ b₀)) (f i))
    (hh : (A.ordinaryBudget U D P hρ hk false u₀ u e hj).h (some p) σ ≤ g)
    (hz : ∀ i, ‖z i‖ < rad e g i) (hu₀ : z u₀ ≠ 0) (hu : z u ≠ 0)
    (t' : ℂˣ) (ht : τ (σ U.time) = t')
    (Y : V.α → ℂˣ)
    (hY : ∀ i, τ (σ (P i) * eval σ z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i) :
    let ψ := τ.comp σ
    let hβ := basis_ne q ι σ
    Small (s := S₀) ν A.physical.commonCode A.physical.rampIndex
        (U.values hβ ψ Y (slotRoot z τ u₀ hu₀ j) t') ∧
      Small (s := S₀) ν A.physical.commonCode A.physical.rampIndex
        (U.values hβ ψ Y (slotRoot z τ u hu j) t') := by
  let W := A.rampRoute U (basis_ne q ι σ) (τ.comp σ) Y
    (slotRoot z τ u₀ hu₀ j) (slotRoot z τ u hu j) t'
  have hm : ((↑(2 ^ b₀ : ℕ) : ℤ) * j) = (e u₀ : ℤ) := by exact_mod_cast hj₀
  have hn : ((↑(2 ^ b₀ : ℕ) : ℤ) * j) = (e u : ℤ) := by exact_mod_cast hj₁
  refine small_common τ (σ := σ) (z := z) (c := A.physical.commonCode)
    (x := U.coeff P) (f := ShutterRoots.Marking.perturb (V := V) f)
    (LocalEstimates.Facet.wild_coprime hN) hν ultrametric W (S₀).R hm hn
    (fun i _ => ShutterRoots.Marking.based_perturb f hf i)
    (A.sharedRates_nonneg hk) A.shared_ratios (fun i => (hρ i).nonneg _ _)
    (fun i _ => ShutterRoots.Marking.bill_perturb f H i) hh hz ?_ ?_ ?_
  · unfold W
    rw [zpow_natCast, A.rampRoute_left]
    rfl
  · unfold W
    rw [zpow_natCast, A.rampRoute_right]
    rfl
  · intro i hi
    rw [A.ramp_position] at hi
    exact U.match_common (basis_ne q ι σ) P f σ z τ Y (slotRoot z τ u₀ hu₀ j) t' ht hY i hi

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
