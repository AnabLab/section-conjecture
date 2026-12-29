import SectionConjecture.LogBound.InitialMotions.Read

/-!
# The initial motion of each letter

Proof-OrdinaryRun §§3 and 9.2. The two kinds of pure motion
have different support and evaluation conditions.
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

/-- A pure motion either introduces a power of one variable or
uses a displaced nonzero root. Zero displacement includes all the
fixed constants and the common time coordinate. -/
inductive Source (L K : Type) [Field K] where
  | slot (a : L) (k : ℕ)
  | shifted (x : K) (hx : x ≠ 0) (f : Puiseux L K)

namespace Source

variable [Fintype L] [DecidableEq L] [CharZero K] {N : ℕ} [NeZero N]
  {S : Shape} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod N) →* Perm Λ) (i : S.Q) (e : L → ℕ+)
  (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)

/-- One unit from the chosen source, in arithmetic order. -/
def unit : Source L K → Matrix.GeneralLinearGroup (Λ × Fin D) (Puiseux L K)
  | .slot a k => pureVarUnit e D hζ (translationAction_add pc i) 1 a k
  | .shifted _ hx f => gate hx f pc i D hζ

variable {v : Option Nat.Primes} (σ : K →+* completedAt v) (z : L → completedAt v)
  (τ : completedAt v →+* ℂ) (ν : AbsoluteValue ℂ ℝ)
  {y : S.Q → ℂˣ} (P : TorusActions.Endpoint N y) (s : Finset S.Q)

/-- The endpoint test on the coordinate being introduced. -/
def Reaches (h : L → ℝ) : Source L K → Prop
  | .slot a k => N * k = (e a : ℕ) ∧ z a ≠ 0 ∧ τ (z a ^ k) = P.r i
  | .shifted x _ f => Based f ∧ Bill e v σ h 0 (-10 * wild v N) f ∧
      τ (σ x * eval σ z (radical N f : Puiseux L K)) = P.r i

theorem reads (hi : i ∉ s) (hv : Radicals.Tame N ν) (hζ' : τ (σ ζ) = P.ζ)
    {h : L → ℝ} (hz : ∀ j, ‖z j‖ < rad e h j)
    {a : Source L K} (ha : a.Reaches i e σ z τ P h) :
    Reads pc i D σ z τ ν P s (a.unit pc i e D hζ) := by
  cases a with
  | slot a k =>
    obtain ⟨hk, hza, hr⟩ := ha
    exact reads_variable pc i D hζ σ z τ ν P s hi hv hζ' (e := e) (k := k)
      (by exact_mod_cast hk) hza (by rw [zpow_natCast]; exact hr)
  | shifted x hx f =>
    obtain ⟨hf, H, hr⟩ := ha
    exact reads_gate hx f pc i D hζ σ z τ ν P s hi hv hζ' hf H hz hr

end Source

end
end SectionConjecture.LogBound.InitialMotions
