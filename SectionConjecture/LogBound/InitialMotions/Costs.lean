import SectionConjecture.LogBound.InitialMotions.Source

/-!
# Costs of the two kinds of initial motion

Trchoice 61–88. Slot powers incur poles. A displaced centre
pays for the height of the power of its constant root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open ArcGates ScalarGates TorusActions TorusCovariance
open Equiv (Perm)

variable {L K : Type} [Field K]

namespace Source

variable [Fintype L] [DecidableEq L] [CharZero K] {N : ℕ} [NeZero N]
  {S : Shape} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod N) →* Perm Λ) (i : S.Q) (e : L → ℕ+)
  (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)


variable [NumberField K]
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
  (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))

/-- The endpoint variable needs a pole allowance. For a based
displacement only its own slopes enter the budget. -/
def cost (N : ℕ) : Source L K → GrowthBudget K e
  | .slot a k => pureVarBudget K e N D 1 a k (Int.natCast_nonneg k)
  | .shifted x _ _ => budget hρ N D e (x ^ N)

/-- Only displaced coordinates require coefficient estimates. -/
def Priced (N : ℕ) (ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ) :
    Source L K → Prop
  | .slot .. => True
  | .shifted _ _ f => Based f ∧
      ∀ v (σ : K →+* completedAt v), Bill e v σ (ρ v σ) 0 (-10 * wild v N) f

theorem stored (φ : K →+* qbar) {a : Source L K} (ha : a.Priced e N ρ) :
    FullRows.Stored φ (a.cost e D hρ N) (upU φ (a.unit pc i e D hζ)) := by
  cases a with
  | slot a k =>
    rw [unit, upU_pureVarUnit]
    exact stored_pureVarGate φ e D hζ (translationAction_add pc i) 1 a (Int.natCast_nonneg k)
  | shifted x hx f =>
    obtain ⟨hf, H⟩ := ha
    exact stored_gate hx f pc i D hζ hρ φ hf H rfl

end Source

end
end SectionConjecture.LogBound.InitialMotions
