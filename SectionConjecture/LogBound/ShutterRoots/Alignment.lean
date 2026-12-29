import SectionConjecture.LogBound.ShutterRoots.Evaluation
import SectionConjecture.LogBound.ShutterRoots.Displacements

/-!
# Alignment of the arc ramp at the chosen prime

Proof-OrdinaryRun §3 and Proof-ScalarJunction. Only the evaluations
of the point roots are needed at the stationary indices.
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
  {u t : L} {j m₀ : ℕ}
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

omit [CharZero K] in
theorem time_position : A.physical.timeIndex = Sum.inr 0 := by
  rw [MarkedWindows.PhysicalTape.timeIndex, A.physical_coord]
  rfl

omit [DecidableEq L] in
/-- The five marking equations of the mixed ramp gate. The endpoint
on the right is also the initial marking of the shutter step. -/
theorem aligned {u₀ : L} (j₀ : ℕ) (hu₀ : z u₀ ≠ 0) (hu : z u ≠ 0) (ht : z t ≠ 0)
    (P : V.α → K) (f : V.α → Puiseux L K) (Y : V.α → ℂˣ)
    (hY : ∀ i, τ (σ (P i) * eval σ z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i) :
    let W := A.rampRoute U (basis_ne q ι σ) (τ.comp σ) Y (slotRoot z τ u₀ hu₀ j₀)
      (slotRoot z τ u hu j) (slotRoot z τ t ht m₀)
    τ (σ U.ζ) = W.left.ζ ∧
    τ (z u₀ ^ (j₀ : ℤ)) = W.left.r A.physical.rampIndex ∧
    τ (z u ^ (j : ℤ)) = W.right.r A.physical.rampIndex ∧
    τ (z t ^ (m₀ : ℤ)) = W.left.r A.physical.timeIndex ∧
    ∀ i ≠ A.physical.rampIndex, i ≠ A.physical.timeIndex →
      τ (σ (U.coeff P i) * eval σ z
        (radical (2 ^ b₀) (ShutterRoots.Marking.perturb (V := V) f i) : Puiseux L K)) =
          W.left.r i := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [zpow_natCast, A.rampRoute_left]
    rfl
  · rw [zpow_natCast, A.rampRoute_right]
    rfl
  · rw [zpow_natCast, A.time_position]
    rfl
  · intro i hi hi'
    rw [A.ramp_position] at hi
    rw [A.time_position] at hi'
    exact U.match_perturbed (basis_ne q ι σ) P f σ z τ Y
      (slotRoot z τ u₀ hu₀ j₀) (slotRoot z τ t ht m₀) hY i hi hi'

variable [HasFullValueGroup] [NumberField K]

omit [CharZero K] [Fintype L] in
/-- Both charges of the shutter budget vanish locally for the
chosen marking at the odd place. -/
theorem markedBudget_zero (hk : 0 ≤ k) (hN : ¬ p.val ∣ 2 ^ b₀)
    (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1) (hθ : ‖σ (ι θ)‖ < 1)
    (u t : L) (e : L → ℕ+) (D₁ D₂ : ℕ) :
    let s := A.shutterBudget U.X u t hk e b₀ D₁ D₂ (U.X 1) U.ρ
    s.b (some p) σ = 0 ∧ s.h (some p) σ = 0 :=
  A.shutterBudget_zero U.X u t hk e b₀ D₁ D₂ _ _ σ U.roots hN U.roots.binary U.mid
    (two_norm τ hν odd U.roots.binary) (middle_norm hθ U.mid)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
