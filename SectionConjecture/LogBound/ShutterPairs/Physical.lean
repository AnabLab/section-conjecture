import SectionConjecture.LogBound.ShutterPairs.Collection

/-!
# Storage of the physical shutter

Pocode 148–193. Use the two actual steps of the physical tape,
including the additions to the second list.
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

/-- The label action with the wire instances of a general shape. -/
abbrev LabelAction (S : Shape) (b₀ : ℕ) (Λ : Type) :=
  Matrix.GeneralLinearGroup S.Wire (ZMod (2 ^ b₀)) →* Perm Λ

variable [Fintype L] [CharZero K] {b₀ : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : LabelAction
    (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
  (D₁ D₂ : ℕ) {ζ c₂ ρ : K} (hζ : IsPrimitiveRoot ζ (2 ^ b₀)) (hc : c₂ ≠ 0) (hr : ρ ≠ 0)

/-- The physical shutter, with its two changes and two fresh slots. The
time used by the middle root is the time of the original switches. -/
def shutterPair (e : L → ℕ+) (u t : L) (j m₀ : ℕ) : Air L K ((Λ × Fin D₁) × Fin D₂) :=
  ShutterPairs.pair (S := S₀) A.physical.step A.physical.i pc D₁ D₂ hζ
    (fun s w => A.shutterSeries X s w u t j m₀) e t (ι θ) hc hr

variable [NumberField K] {e : L → ℕ+}

/-- Storage of the two physical changes. Both steps are controlled by
the single slope computed from the rates of the full tape. -/
theorem shutter_stored (φ : K →+* qbar) (s : GrowthBudget K e)
    (hut : u ≠ t) (hj : 2 ^ b₀ * j = (e u : ℕ))
    (hρ : ρ ^ (2 ^ b₀) = 1 + ι θ)
    (ht : ∀ v σ, 10 * wild v (2 ^ b₀) + log ‖σ (1 + ι θ)⁻¹‖ ≤ s.h v σ t)
    (hu : ∀ v σ, A.shutterSlope X (2 ^ b₀) (S₀).R c₂ ρ v σ ≤ s.h v σ u)
    (hb : Pays (S := S₀) A.physical.step A.physical.i D₁ D₂ (2 ^ b₀) c₂ ρ s) :
    FullRows.Stored φ (s.merge s) (upU φ (A.shutterPair X pc D₁ D₂ hζ hc hr e u t j m₀)) := by
  exact ShutterPairs.stored (S := S₀) A.physical.step A.physical.i pc D₁ D₂ hζ
    (fun r w => A.shutterSeries X r w u t j m₀) t (ι θ) hc hr φ s
    (hρ ▸ pow_ne_zero _ hr) ht (fun r w => A.shutter_based X r w hut hj)
    (fun v σ r w => A.shutter_bill X r w σ hut hj (s.h_nonneg v σ))
    (fun v σ r w g hg => A.root_price X r w hut hj σ hg (hu v σ)) hb

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table
