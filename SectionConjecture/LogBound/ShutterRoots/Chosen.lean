import SectionConjecture.LogBound.ShutterRoots.Heights
import SectionConjecture.LogBound.ShutterRoots.Ramp

/-!
# Storage with the common marked roots

Proof-ScalarJunction and Proof-UniversalPrices §3. The powered
heights pay the ramp slope of both shutter steps.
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
  {u t : L} {j m₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D₁ D₂ : ℕ)

/-- Use the generator and roots of the common marking for both
physical changes. Only one root of 2 is needed. -/
def markedPair (h1 : 1 + ι θ ≠ 0) (e : L → ℕ+) (u t : L) (j m₀ : ℕ) :
    Air L K ((Λ × Fin D₁) × Fin D₂) :=
  A.shutterPair U.X pc D₁ D₂ U.primitive
    (show U.X 1 ≠ 0 from fun h => two_ne_zero
      (U.roots.binary.symm.trans (by rw [h, zero_pow (NeZero.ne _)])))
    (show U.ρ ≠ 0 from fun h => h1 (U.mid.symm.trans (by rw [h, zero_pow (NeZero.ne _)])))
    e u t j m₀

variable [NumberField K] {e : L → ℕ+}

/-- The common marking gives storage at the computed budget. -/
theorem stored_markedPair (φ : K →+* qbar) (hk : 0 ≤ k) (h1 : 1 + ι θ ≠ 0)
    (hut : u ≠ t) (hj : 2 ^ b₀ * j = (e u : ℕ)) :
    let s := A.shutterBudget U.X u t hk e b₀ D₁ D₂ (U.X 1) U.ρ
    FullRows.Stored φ (s.merge s) (upU φ (A.markedPair U pc D₁ D₂ h1 e u t j m₀)) := by
  unfold markedPair
  exact A.stored_shutterPair U.X pc D₁ D₂ U.primitive _ _ φ hk hut hj U.roots.binary U.mid

/-- Cost of the ramp slope in the original heights, with no choice
of number field extension or marked root entering the bound. -/
theorem rate_markedSlope (hk : 0 ≤ k) :
    let n : ℕ := 2 ^ b₀
    let D := multiplier p ⌊ramp B k⌋₊ ^ m
    let G := code B true R R k
    LocalEstimates.Facet.Rate K (A.shutterSlope U.X n (S₀).R (U.X 1) U.ρ)
      ((1 / (n : ℝ))⁻¹ * ((2 / n) * 1 + (4 * (S₀).R / n) * (1 + log n)) +
        ∑ i, A.rates true (ShutterMonomials.fixed V i) *
          (2 * Arith.height (ShutterRoots.Marking.centres D G (ι q.β) i)) +
        A.rates true (.inr 4) * (2 * Arith.height (2 : K) + 2 * Arith.height (1 + ι θ) + 2)) := by
  dsimp only
  have hp := A.rate_shutterSlope U.X hk (2 ^ b₀) (S₀).R (U.X 1) U.ρ
  rw [U.stationary_price (V := V) (A.rates true), coverPrice,
    mul_comm _ (A.rates true (.inr 4)), mul_assoc (A.rates true (.inr 4)),
    U.middle_price] at hp
  exact hp

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
