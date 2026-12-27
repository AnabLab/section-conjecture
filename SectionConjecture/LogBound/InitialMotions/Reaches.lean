import SectionConjecture.LogBound.InitialMotions.Physical
import SectionConjecture.LogBound.InitialMotions.Ordered

/-!
# All the prescribed roots at the start of the ramp

Proof-OrdinaryRun §9.2. The same point entries, generator, time
and deep ramp root determine the initial motions and the ramp.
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

variable [Fintype L] {e : L → ℕ+} {v₀ : Option Nat.Primes} {g : L → ℝ}
    (σ : K →+* completedAt v₀) (z : L → completedAt v₀)
    (τ : completedAt v₀ →+* ℂ)
    (Y : V.α → ℂˣ) (u' t' : ℂˣ)

/-- Every initial motion reaches its prescribed entry at the left
vertex of the ordinary ramp. -/
theorem initial_reaches (hf : ∀ i, Based (f i))
    (H : ∀ i, Bill e v₀ σ g 0 (-10 * wild v₀ (2 ^ b₀)) (f i))
    (hY : ∀ i, τ (σ (P i) * eval σ z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i)
    (hj : 2 ^ b₀ * j = (e u₀ : ℕ)) (hu₀ : z u₀ ≠ 0) (hu : τ (z u₀ ^ j) = u')
    (ht : if arc then 2 ^ b₀ * m₀ = (e t : ℕ) ∧ z t ≠ 0 ∧ τ (z t ^ m₀) = t'
      else τ (σ U.time) = t')
    (i : (parameters V T W hR sel anchor).model.Q) :
    (A.initial U P f hP hβ hθ arc u₀ t j m₀ i).Reaches (S := S₀)
      i e σ z τ (U.endpoint hβ (τ.comp σ) Y u' t') g := by
  unfold initial
  split
  next hi =>
    subst i
    refine ⟨hj, hu₀, ?_⟩
    rw [A.ramp_position]
    exact hu
  next hi =>
    split
    next ht' =>
      obtain ⟨rfl, rfl⟩ := ht'
      rw [A.time_position]
      exact ht
    next ht' =>
      refine ⟨ShutterRoots.Marking.based_perturb f hf i,
        ShutterRoots.Marking.bill_perturb f H i, ?_⟩
      rw [A.ramp_position] at hi
      cases arc
      · exact U.match_common hβ P f σ z τ Y u' t' ht hY i hi
      · rw [A.time_position] at ht'
        exact U.match_perturbed hβ P f σ z τ Y u' t' hY i hi (fun h => ht' ⟨rfl, h⟩)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
