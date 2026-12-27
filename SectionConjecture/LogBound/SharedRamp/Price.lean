import SectionConjecture.LogBound.SharedRamp.Values
import SectionConjecture.LogBound.SharedRamp.Reverse

/-!
# Total charge for the ordinary ramp slopes

Proof-UniversalPrices §3. The two mesh orders each contribute
one copy of the stationary height bound.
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
open scoped BigOperators

private theorem cancelOrder {I : Type} (s : Finset I) (N d : ℕ) [NeZero N]
    (r : I → ℝ) (x y : I → K) (hy : ∀ i, x i ^ N = y i) :
    (N : ℝ) * ((2 / N) * 1 + (4 * d / N) * (1 + log N) +
      (∑ i ∈ s, r i * (2 * height (x i)) + ∑ i ∈ s, r i / N * 1)) =
    2 + 4 * d * (1 + log N) + ∑ i ∈ s, r i * (2 * height (y i) + 1) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · field_simp
  · rw [← hy, height_pow]
    field_simp

omit [Fintype L] [DecidableEq L] in
private theorem axis_ratio {N : ℕ} (hj : 0 < (j : ℤ))
    (hj₀ : N * j = (e u₀ : ℕ)) (hj₁ : N * j = (e u : ℕ)) :
    ((e u₀ : ℝ) + e u) / (j : ℤ) = 2 * (N : ℝ) := by
  have h : (j : ℝ) ≠ 0 := (show 0 < (j : ℝ) by exact_mod_cast hj).ne'
  rw [← hj₀, ← hj₁, Nat.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- The sum of slopes uses only the heights of the unrooted values
and the given displacement rates. All monomial coefficients are
charged with the shared list's exponents. -/
theorem ordinaryBudget_slopes (hk : 0 ≤ k) (arc : Bool) (hj : 0 < (j : ℤ))
    (hj₀ : 2 ^ b₀ * j = (e u₀ : ℕ)) (hj₁ : 2 ^ b₀ * j = (e u : ℕ))
    (y : V.α → K) (hy : ∀ i, P i ^ (2 ^ b₀) = y i) :
    let Y := rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k) arc y
    ∑ i, ∑' v, 𝔼 σ, (A.ordinaryBudget U D P hρ hk arc u₀ u e hj).h v σ i ≤
      2 + 2 * (2 + 4 * (S₀).R * (1 + log (2 ^ b₀ : ℕ)) +
        ∑ i ∈ Finset.univ.erase A.physical.rampIndex,
          A.sharedRates i * (2 * height (Y i) + 1)) + ∑ i, Rρ i := by
  dsimp only
  refine (pertBudget_slopes_le (c := A.physical.commonCode) e D u₀ u hj
    A.physical.rampIndex (A.sharedRates_nonneg hk) (A.rampCoeffs U P arc) (2 ^ b₀) hρ).trans
    (le_of_eq ?_)
  erw [axis_ratio hj hj₀ hj₁, mul_assoc (2 : ℝ) (↑(2 ^ b₀ : ℕ)),
    cancelOrder _ _ _ _ _ _ (A.rampCoeffs_pow U P arc y hy)]
  rfl

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
