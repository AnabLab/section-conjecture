import SectionConjecture.LogBound.ShutterPairs.Physical

/-!
# The physical shutter in the receiver register

Pocode 148–193. Match the actual monomials of both steps at their
common stationary values.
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
variable {L : Type} [DecidableEq L] (X : Fin 4 → K) {u t : L} {j m₀ N : ℕ}

open ScalarGates FullRows ShutterPairs
open Equiv (Perm)

variable [Fintype L] [CharZero K] {b₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D₁ D₂ : ℕ) {ζ c₂ ρ : K} (hζ : IsPrimitiveRoot ζ (2 ^ b₀)) (hc : c₂ ≠ 0) (hr : ρ ≠ 0)
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable [HasFullValueGroup] {e : Option L → ℕ+} {h₀ : Option L → ℝ}
  (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)

/-- The two physical steps and their inverse in the tapped order.
Only the roots of the four stationary factors, ramp, time and shutter
are read at the first endpoint. -/
theorem shutter_returns (hut : u ≠ t) (hj : 2 ^ b₀ * j = (e (some u) : ℕ))
    (hX : ShutterMonomials.Roots (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) X)
    (hN : ¬ p.val ∣ 2 ^ b₀) (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
    (h₂ : c₂ ^ (2 ^ b₀) = 2) (hρ : ρ ^ (2 ^ b₀) = 1 + ι θ)
    (hθ : ‖σ (ι θ)‖ < 1) (hzt : z t ^ (e (some t) : ℕ) = σ (ι θ))
    (hh : 0 ≤ h₀) (hz : ∀ j, ‖z j‖ < rad (fun l => e (some l)) (fun l => h₀ (some l)) j)
    {y : output V → ℂˣ} (P : TorusActions.Endpoint (2 ^ b₀) y) (two : (y (.inr 4) : ℂ) = 2)
    (hζa : τ (σ ζ) = P.ζ) (hra : τ (σ c₂) = P.r (.inr 4))
    (hx : ∀ i, τ (σ (X i)) = P.r (ShutterMonomials.fixed V i))
    (hu : τ (z u ^ j) = P.r (.inr 2)) (ht : τ (z t ^ m₀) = P.r (.inr 0)) :
    Returns (S := S₀) A.physical.step A.physical.i pc D₁ D₂ σ z τ
      (A.shutterPair X pc D₁ D₂ hζ hc hr (fun j => e (some j)) u t j m₀) := by
  exact ShutterPairs.returns (S := S₀) (e := e) (h := h₀) (t := t)
    A.physical.step A.physical.i pc D₁ D₂ hζ (fun r w => A.shutterSeries X r w u t j m₀)
    hc hr σ z τ (LocalEstimates.Facet.wild_coprime hN) hν odd h₂ hρ hθ hzt hh hz
    (fun r w => A.shutter_based (e := fun l => e (some l)) X r w hut hj)
    (fun r w => A.local_shutter (e := fun l => e (some l)) X σ hX r w hut hj
      (fun l => hh (some l)))
    P (by rw [A.shutter_position]; exact two) hζa (by rw [A.shutter_position]; exact hra)
    (fun r w => A.shutter_eval X r w σ z τ (fun i => P.r i) hx hu ht)

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
