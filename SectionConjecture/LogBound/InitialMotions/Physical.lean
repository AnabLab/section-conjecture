import SectionConjecture.LogBound.InitialMotions.Costs
import SectionConjecture.LogBound.SharedRamp.Price

/-!
# Pure motions for all letters of the physical tape

Proof-OrdinaryRun §§1, 3 and 9.2. Use exactly the stationary
roots and displacement series specified at the shared ramp.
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
open ScalarGates InitialMotions
variable {L : Type} (P : V.α → K) (f : V.α → Puiseux L K)
  (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0) (hθ : ι θ ≠ 0)
  (arc : Bool) (u₀ t : L) (j m₀ : ℕ)

private theorem initial_ne (i : output V) (hP : ∀ i, P i ≠ 0) (hβ : ι q.β ≠ 0)
    (hθ : ι θ ≠ 0) : U.coeff P i ≠ 0 := by
  rcases i with (i | i) | i
  · exact hP i
  · exact U.nonzero hβ 0
  · fin_cases i
    · change U.time ≠ 0
      exact fun h => hθ (U.clock.symm.trans (by rw [h, zero_pow (NeZero.ne _)]))
    · exact U.nonzero hβ 1
    · exact one_ne_zero
    · exact U.nonzero hβ 2
    · exact U.nonzero hβ 1
    · exact U.nonzero hβ 3

/-- Motion from the identity in any coordinate of the full shape.
On the common list the time root is constant. On the arc its slot
is read with the same power as in the ramp and the shutter. -/
def initial (i : (parameters V T W hR sel anchor).model.Q) : InitialMotions.Source L K :=
  if i = A.physical.rampIndex then .slot u₀ j
  else if arc ∧ i = A.physical.timeIndex then .slot t m₀
  else .shifted (U.coeff P i) (initial_ne U P i hP hβ hθ)
    (ShutterRoots.Marking.perturb (V := V) f i)

variable [Fintype L]
  {e : L → ℕ+} {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ}

/-- Both kinds of initial motion can be stored with the same
point estimates as the ramp. -/
theorem initial_priced (hf : ∀ i, Based (f i))
    (H : ∀ v (σ : K →+* completedAt v), ∀ i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (i : (parameters V T W hR sel anchor).model.Q) :
    (A.initial U P f hP hβ hθ arc u₀ t j m₀ i).Priced e (2 ^ b₀) ρ := by
  unfold initial
  split
  · exact trivial
  split
  · exact trivial
  exact ⟨ShutterRoots.Marking.based_perturb f hf i,
    fun v σ => ShutterRoots.Marking.bill_perturb f (H v σ) i⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
