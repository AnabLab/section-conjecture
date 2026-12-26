import SectionConjecture.LogBound.PointRoots.Evaluate

/-!
# Matched powers on the two lists

Proof-OrdinaryRun §§1 and 9.2. Each list has its own marked
point roots. Their powers agree exactly when the arithmetic values do.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointRoots

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith ArcGates
open scoped Classical

variable {I L M K : Type} [Fintype L] [Fintype M] [Field K] [CharZero K]
  {N : ℕ} [NeZero N] {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {e : L → ℕ+} {g : L → ℝ} {z : L → completedAt v}

/-- Local hypotheses at the chosen point. The strict inequalities
are shared by all letters of the list. -/
structure Sample (I : Type) (N : ℕ) (σ : K →+* completedAt v)
    (z : L → completedAt v) (e : L → ℕ+) (g : L → ℝ) where
  P : I → K
  nonzero : ∀ i, P i ≠ 0
  f : I → Puiseux L K
  based : ∀ i, Based (f i)
  bill : ∀ i, Bill e v σ g 0 (-10 * wild v N) (f i)
  strict : ∀ j, ‖z j‖ < rad e g j

namespace Sample

variable (a : Sample I N σ z e g) (τ : completedAt v →+* ℂ)

/-- The complete marked tuple, before the choice of coordinate order. -/
def roots (i : I) : ℂˣ :=
  root σ z τ (a.nonzero i) (a.based i) (a.bill i) a.strict

/-- The underlying point has no chosen radical. -/
def value (i : I) : completedAt v :=
  σ (a.P i ^ N) * (1 + eval σ z (a.f i))

theorem evaluates (i : I) :
    τ (σ (a.P i) * eval σ z (radical N (a.f i) : Puiseux L K)) = a.roots τ i := rfl

theorem power (i : I) :
    ((a.roots τ i ^ N : ℂˣ) : ℂ) = τ (a.value i) :=
  root_pow σ z τ (a.nonzero i) (a.based i) (a.bill i) a.strict

omit [CharZero K] [NeZero N] in
theorem value_eq (y : I → K) (h : ∀ i, a.P i ^ N = y i) (i : I) :
    a.value i = eval σ z (HahnSeries.C (y i) * (1 + a.f i)) := by
  have ha : Absolute σ z (a.f i) := absoluteM_of_lt (a.bill i) a.strict () ()
  rw [value, h, eval_mul (absolute_C _) (absolute_one.add ha),
    eval_C, eval_add absolute_one ha, eval_one]

variable {z' : M → completedAt v} {e' : M → ℕ+} {g' : M → ℝ}
  (b : Sample I N σ z' e' g')

theorem matches_iff :
    (∀ i, a.roots τ i ^ N = b.roots τ i ^ N) ↔ a.value = b.value := by
  constructor
  · intro h
    funext i
    apply τ.injective
    rw [← a.power, ← b.power, h]
  · intro h i
    apply Units.ext
    rw [a.power, b.power, h]

/-- Direct input from the underlying point comparison, even when the
two series use different centres and different variable sets. -/
theorem match_of_eval (x y : I → K) (hx : ∀ i, a.P i ^ N = x i) (hy : ∀ i, b.P i ^ N = y i)
    (h : ∀ i, eval σ z (HahnSeries.C (x i) * (1 + a.f i)) =
      eval σ z' (HahnSeries.C (y i) * (1 + b.f i))) :
    ∀ i, a.roots τ i ^ N = b.roots τ i ^ N := by
  apply (a.matches_iff τ b).mpr
  funext i
  rw [a.value_eq x hx, b.value_eq y hy, h]

end Sample

end
end SectionConjecture.LogBound.PointRoots
