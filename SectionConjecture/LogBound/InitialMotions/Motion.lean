import SectionConjecture.LogBound.InitialMotions.Displaced

/-!
# Storage of an initial motion

Trchoice 61–88, Proof-OrdinaryRun §9.2. Move the chosen
coordinate without activating any monomial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open ArcGates ScalarGates TorusActions TorusCovariance
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {x : K} (hx : x ≠ 0) (f : Puiseux L K)
  {S : Shape} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod N) →* Perm Λ) (i : S.Q)
  (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)

/-- A translation on a fresh mode register from the identity to
the marked displacement. There are no active sheets at this step. -/
def gate : Matrix.GeneralLinearGroup (Λ × Fin D) (Puiseux L K) :=
  arcGateUnit D hζ (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ))
    (fun _ _ => (mul_one 1).symm) (translationAction_add pc i)
    (fun a => a.elim) (fun a => a.elim) oneCentre (centre N hx f)

variable [NumberField K] {e : L → ℕ+}
  {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
  (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))

/-- The motion uses the displacement slopes and has no poles.
Only the height of the original centre enters the offset. -/
def budget (N D : ℕ) (e : L → ℕ+) (y : K) : GrowthBudget K e where
  m := 0
  b v σ := pureMidCost v N D (log ‖σ y‖)
  h := ρ
  m_nonneg := le_rfl
  b_nonneg _ _ := pureMidCost_nonneg ..
  h_nonneg v σ j := (hρ j).nonneg v σ
  b_summable := (rate_pureMidCost K N D y).summable
  h_summable j := (hρ j).summable

theorem stored_gate (φ : K →+* qbar) (hf : Based f)
    (H : ∀ v (σ : K →+* completedAt v), Bill e v σ (ρ v σ) 0 (-10 * wild v N) f)
    {y : K} (hy : x ^ N = y) :
    FullRows.Stored φ (budget hρ N D e y) (upU φ (gate hx f pc i D hζ)) :=
  stored_pureArcGate φ (budget hρ N D e y) D hζ
    (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ))
    (fun _ _ => (mul_one 1).symm) (translationAction_add pc i) oneCentre (centre N hx f)
    (bp := fun _ _ => 0) (bp' := fun _ _ => 0)
    (bq := fun v σ => log ‖σ x‖ + infinity v / N)
    (bq' := fun v σ => log ‖σ x⁻¹‖ + infinity v / N)
    (fun _ _ => (bill_oneCentre e).1) (fun _ _ => (bill_oneCentre e).2)
    (fun v σ => (centre_bill hx f hf (H v σ)).1)
    (fun v σ => (centre_bill hx f hf (H v σ)).2)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_sub hy)).1)
    (fun v _ => (arcGateCost_pure_le v D (abs_offset_root_inv_sub hy)).2)

end
end SectionConjecture.LogBound.InitialMotions
