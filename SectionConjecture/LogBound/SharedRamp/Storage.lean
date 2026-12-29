import SectionConjecture.LogBound.SharedRamp.Gates

/-!
# Storage on the two ordinary lists

Proof-OrdinaryRun §6.1. The active terms are charged at the
shared rates. Only the point coordinates carry a displacement bill.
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

/-- The constant tuple charged for the ramp. In the arc calculation
the time monomial takes the place of the constant time root. -/
def rampCoeffs (arc : Bool) : output V → K :=
  if arc then Function.update (U.coeff P) A.physical.timeIndex 1 else U.coeff P

/-- Pole, slope and offset for the ordinary step in both directions. -/
def ordinaryBudget (hk : 0 ≤ k) (arc : Bool) (u₀ u : L) (e : L → ℕ+) (hj : 0 < (j : ℤ)) :=
  pertBudget (c := A.physical.commonCode) e D u₀ u hj A.physical.rampIndex
    (A.sharedRates_nonneg hk) (A.rampCoeffs U P arc) (2 ^ b₀) hρ

theorem stored_commonRamp (φ : K →+* qbar) (hk : 0 ≤ k) (hu : u₀ ≠ u) (hj : 0 < (j : ℤ))
    (hf : ∀ i, Based (f i)) (H : ∀ v (σ : K →+* completedAt v), ∀ i,
      Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i)) :
    FullRows.Stored φ (A.ordinaryBudget U D P hρ hk false u₀ u e hj)
      (upU φ (A.commonRamp U pc D P f e u₀ u j)) := by
  erw [commonRamp, upU_shapeUnit, map_shapeEndpoint_pert, map_shapeEndpoint_pert]
  exact stored_pertGate pc φ e D U.primitive hu hj (A.sharedRates_nonneg hk) A.shared_ratios
    (U.coeff P) (fun i _ => ShutterRoots.Marking.based_perturb f hf i) hρ
    (fun v σ i _ => ShutterRoots.Marking.bill_perturb f (H v σ) i)

theorem stored_arcRamp (φ : K →+* qbar) (hk : 0 ≤ k) (hu : u₀ ≠ u) (hj : 0 < (j : ℤ))
    (hf : ∀ i, Based (f i)) (H : ∀ v (σ : K →+* completedAt v), ∀ i,
      Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i)) (t : L) (m₀ : ℕ) :
    FullRows.Stored φ (A.ordinaryBudget U D P hρ hk true u₀ u e hj)
      (upU φ (A.arcRamp U pc D P f e u₀ u t j m₀)) := by
  erw [arcRamp, upU_shapeUnit, map_shapeEndpoint_mixed, map_shapeEndpoint_mixed]
  exact stored_mixedGate pc φ e D U.primitive hu hj (A.sharedRates_nonneg hk) A.shared_ratios
    (U.coeff P) (fun i _ _ => ShutterRoots.Marking.based_perturb f hf i) hρ
    (fun v σ i _ _ => ShutterRoots.Marking.bill_perturb f (H v σ) i)
    A.physical.time_ne_ramp t (Int.natCast_nonneg m₀)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
