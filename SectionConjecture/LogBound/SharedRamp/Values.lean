import SectionConjecture.LogBound.SharedRamp.Storage

/-!
# Stationary powers in the ramp budget

Proof-UniversalPrices §3. Identify the powers of all the constant
roots used to price the ordinary step.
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

/-- Unrooted values charged to the stationary letters. The two
letters at two use the same value. The arc has a time placeholder. -/
def rampValues (β θ : K) (D : ℕ) (g : EncodingParameters) (arc : Bool)
    (y : V.α → K) : output V → K :=
  Sum.elim (Sum.elim y (fun _ => β))
    ![if arc then 1 else θ, 2, 1, (D : K)⁻¹,
      2, g.H]

omit [NumberField K] in
theorem rampCoeffs_pow (arc : Bool) (y : V.α → K) (hy : ∀ i, P i ^ (2 ^ b₀) = y i)
    (i : output V) :
    A.rampCoeffs U P arc i ^ (2 ^ b₀) =
      rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k) arc y i := by
  have hD := eq_inv_of_mul_eq_one_right U.roots.denominator
  unfold rampCoeffs
  rw [A.time_position]
  rcases i with (i | i) | i
  · cases arc <;> simp [Function.update, ShutterRoots.Marking.coeff, rampValues, hy]
  · cases arc <;> simp [Function.update, ShutterRoots.Marking.coeff, rampValues, U.roots.basis]
  · fin_cases i <;> cases arc <;>
      simp [Function.update, ShutterRoots.Marking.coeff, rampValues, U.roots.binary,
        U.clock, hD, U.roots.factorial] <;>
        intro he <;> have hh := Sum.inr.inj he <;> exfalso <;> revert hh <;> decide

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
