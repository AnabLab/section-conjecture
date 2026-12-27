import SectionConjecture.LogBound.SharedRamp.Arc
import SectionConjecture.LogBound.SharedRamp.Common
import SectionConjecture.LogBound.SharedRamp.Infinity

/-!
# Reading the ordinary gates backwards

Proof-OrdinaryRun §6.2. Interchanging the ramp slots gives
the inverse on the original domain of evaluation.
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
  {u₀ u t : L} {j m₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D : ℕ)
  (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
  [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))

omit [NumberField K] in
/-- Read the constant-time gate backwards by exchanging the ramp
slots, keeping all other arguments. -/
theorem commonRamp_inv :
    (A.commonRamp U pc D P f e u₀ u j)⁻¹ = A.commonRamp U pc D P f e u u₀ j :=
  Units.ext rfl

omit [NumberField K] in
/-- In particular the reversed arc gate uses the original time slot. -/
theorem arcRamp_inv :
    (A.arcRamp U pc D P f e u₀ u t j m₀)⁻¹ = A.arcRamp U pc D P f e u u₀ t j m₀ :=
  Units.ext rfl

omit [Fintype L] in
/-- The radii needed to evaluate the inverse are exactly the ones
used in the forward evaluation, for every place and embedding. -/
theorem ordinaryBudget_swap (hk : 0 ≤ k) (arc : Bool) (u₀ u : L) (hj : 0 < (j : ℤ))
    (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    (A.ordinaryBudget U D P hρ hk arc u u₀ e hj).h v σ =
      (A.ordinaryBudget U D P hρ hk arc u₀ u e hj).h v σ := by
  simp only [ordinaryBudget, pertBudget, rampBudget, pertSlope]
  refine congrArg₂ (· + ·) (congrArg (· + ρ v σ) (add_comm ..)) ?_
  exact congrArg (fun y : L → ℝ => infinity v • y) (add_comm ..)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
