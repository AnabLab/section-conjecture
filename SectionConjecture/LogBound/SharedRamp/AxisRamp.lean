import SectionConjecture.LogBound.SharedRamp.Price

/-!
# The normalized common ramp slope at each axis

Proof-UniversalPrices §3. Sum the stationary contributions in physical
order. The estimate uses the shape before choosing the marking.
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
  {u₀ u : L} {j : ℕ}
  (D : ℕ)
  (P : V.α → K) {e : L → ℕ+}
  [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Rρ : L → ℝ}
  (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Rρ i))
open scoped BigOperators

/-- A height bound on each weighted coordinate pays every slope
of the issued ramp, with the same coefficient for the two orders. -/
theorem ordinaryBudget_axis (hk : 0 ≤ k) (arc : Bool) (hj : 0 < (j : ℤ))
    (hj₀ : 2 ^ b₀ * j = (e u₀ : ℕ)) (hj₁ : 2 ^ b₀ * j = (e u : ℕ))
    (y : V.α → K) (hy : ∀ i, P i ^ (2 ^ b₀) = y i)
    {H C M T₀ : ℝ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    (order : Real.log (2 ^ b₀ : ℕ) ≤ M * H)
    (rate : ∑ i, Rρ i ≤ T₀ * H)
    (coord : ∀ i, PhysicalRatios.common V B k R i *
        (2 * Arith.height (rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) arc y i) + 1) ≤ C * H)
    (l : L) :
    ((A.ordinaryBudget U D P hρ hk arc u₀ u e hj).slope l + 1) / H ≤
      7 + 8 * (S₀).R * (1 + M) + 2 * Fintype.card (output V) * C + T₀ := by
  let Y := rampValues (ι q.β) (ι θ) (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k) arc y
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hs : ∑ i ∈ Finset.univ.erase A.physical.rampIndex,
      A.sharedRates i * (2 * Arith.height (Y i) + 1) ≤
      Fintype.card (output V) * (C * H) := by
    refine (Finset.sum_le_sum (g := fun _ => C * H) fun i _ => ?_).trans ?_
    · rw [sharedRates, MarkedWindows.PhysicalTape.rates, A.physical_coord]
      exact coord i
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_nonneg hC hp.le)
  let w := A.ordinaryBudget U D P hρ hk arc u₀ u e hj
  have hw : w.slope l ≤ ∑ i, w.slope i :=
    Finset.single_le_sum (f := w.slope) (fun i _ => w.slope_nonneg i) (Finset.mem_univ l)
  have total := hw.trans (A.ordinaryBudget_slopes U D P hρ hk arc hj hj₀ hj₁ y hy)
  have mesh := mul_le_mul_of_nonneg_left (add_le_add hH order)
    (Nat.cast_nonneg (α := ℝ) (S₀).R)
  rw [div_le_iff₀ hp]
  dsimp only [w, Y] at total hs
  linarith only [total, hs, hH, mesh, rate]

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
