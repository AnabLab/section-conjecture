import SectionConjecture.LogBound.InitialMotions.Motion
import SectionConjecture.LogBound.InitialMotions.Prefix

/-!
# Reading the initial gates on successive prefixes

Proof-OrdinaryRun §9.2. A fresh coordinate starts at one. The
target root is enough to identify the step and its inverse.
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
  {v : Option Nat.Primes} (σ : K →+* completedAt v) (z : L → completedAt v)
  (τ : completedAt v →+* ℂ) (ν : AbsoluteValue ℂ ℝ)
  {y : S.Q → ℂˣ} (P : Endpoint N y) (s : Finset S.Q)

/-- Read the two directions of one pure step, with mode first. -/
def Reads (M : Matrix.GeneralLinearGroup (Λ × Fin D) (Puiseux L K)) : Prop :=
  let A := enter P s i
  ((evalM σ z M.val).map τ).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν 0 D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) ∧
    ((evalM σ z M.inv).map τ).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      ((back A).relPort pc ν 0 D A.right A.left : Matrix (Fin D × Λ) (Fin D × Λ) ℂ)

theorem reads_gate (hi : i ∉ s) (hv : Radicals.Tame N ν) (hζ' : τ (σ ζ) = P.ζ)
    {e : L → ℕ+} {h : L → ℝ} (hf : Based f) (H : Bill e v σ h 0 (-10 * wild v N) f)
    (hz : ∀ j, ‖z j‖ < rad e h j)
    (hr : τ (σ x * eval σ z (radical N f : Puiseux L K)) = P.r i) :
    Reads pc i D σ z τ ν P s (gate hx f pc i D hζ) := by
  obtain ⟨ha, hb⟩ := centre_absolute hx f hf H hz
  have h₀ : τ (eval σ z ((oneCentre (L := L) (K := K)).root : Puiseux L K)) =
      (enter P s i).left.r i := by
    rw [enter_left P s hi]
    simp [oneCentre, eval_one]
  have h₁ : τ (eval σ z ((centre N hx f).root : Puiseux L K)) =
      (enter P s i).right.r i := by
    rw [centre_eval hx f hf H hz, enter_right, hr]
  constructor
  · exact pureArcGate_eq_relPort τ pc ν (active_zero S i) hv D (enter P s i) hζ
      oneCentre (centre N hx f) (by simp [oneCentre]) (by simp [oneCentre]) ha hb hζ' h₀ h₁
  · exact pureArcGate_eq_relPort τ pc ν (active_zero S i) hv D (back (enter P s i)) hζ
      (centre N hx f) oneCentre ha hb (by simp [oneCentre]) (by simp [oneCentre]) hζ' h₁ h₀

variable [DecidableEq L]

/-- The variable motion uses the marked slot power at both the arc
time coordinate and the deep ramp coordinate. -/
theorem reads_variable (hi : i ∉ s) (hv : Radicals.Tame N ν) (hζ' : τ (σ ζ) = P.ζ)
    {e : L → ℕ+} {a : L} {k : ℤ} (hk : (N : ℤ) * k = e a)
    (ha : z a ≠ 0) (hr : τ (z a ^ k) = P.r i) :
    Reads pc i D σ z τ ν P s (pureVarUnit e D hζ (translationAction_add pc i) 1 a k) := by
  have h₀ : τ (σ ((1 : Kˣ) : K)) = (enter P s i).left.r i := by
    rw [enter_left P s hi]
    simp
  have h₁ : τ (z a ^ k) = (enter P s i).right.r i := by rw [enter_right, hr]
  exact ⟨pureVarUnit_eq_relPort τ pc ν (active_zero S i) hv D (enter P s i) hζ e 1
      hk ha hζ' h₀ h₁,
    pureVarUnit_inv_eq_relPort τ pc ν (active_zero S i) hv D (back (enter P s i)) hζ e 1
      hk ha hζ' h₁ h₀⟩

end
end SectionConjecture.LogBound.InitialMotions
