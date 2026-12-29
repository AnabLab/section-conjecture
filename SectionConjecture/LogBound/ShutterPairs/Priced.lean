import SectionConjecture.LogBound.ShutterPairs.Budget

/-!
# The physical shutter at its computed price

Pocode 148–193. Combine the two slot changes for the concrete
merged budget.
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

variable [NumberField K] {e : L → ℕ+}

/-- The two changes are stored for the concrete budget. Both use
the time exponent `m₀` and the ramp exponent `j`. -/
theorem stored_shutterPair (φ : K →+* qbar) (hk : 0 ≤ k)
    (hut : u ≠ t) (hj : 2 ^ b₀ * j = (e u : ℕ))
    (h₂ : c₂ ^ (2 ^ b₀) = 2) (hρ : ρ ^ (2 ^ b₀) = 1 + ι θ) :
    let s := A.shutterBudget X u t hk e b₀ D₁ D₂ c₂ ρ
    FullRows.Stored φ (s.merge s) (upU φ (A.shutterPair X pc D₁ D₂ hζ hc hr e u t j m₀)) := by
  apply A.shutter_stored X pc D₁ D₂ hζ hc hr φ _ hut hj hρ
  · intro v σ
    simp only [shutterBudget, ite_true, map_inv₀, norm_inv, log_inv]
    exact add_le_add_right (neg_le_abs _) _
  · intro v σ
    simp [shutterBudget, hut]
  · exact A.shutter_paid X u t hk e b₀ D₁ D₂ h₂ hρ

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
