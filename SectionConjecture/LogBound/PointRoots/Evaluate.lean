import SectionConjecture.LogBound.InitialMotions.Displaced

/-!
# Point markings by evaluation at either place

Proof-OrdinaryRun §§1 and 9. Evaluate the radical and its
inverse on the same strict polydisk. Their product is one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointRoots

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open InitialMotions ArcGates
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {v : Option Nat.Primes} {e : L → ℕ+} {g : L → ℝ}
  (σ : K →+* completedAt v) (z : L → completedAt v) (τ : completedAt v →+* ℂ)
  {x : K} (hx : x ≠ 0) {f : Puiseux L K}
  (hf : Based f) (H : Bill e v σ g 0 (-10 * wild v N) f)
  (hz : ∀ j, ‖z j‖ < rad e g j)

include hf H hz hx in
private theorem inverse :
    τ (σ x * eval σ z (radical N f : Puiseux L K)) *
      τ (eval σ z (↑(centre N hx f).root⁻¹ : Puiseux L K)) = 1 := by
  obtain ⟨ha, hb⟩ := centre_absolute hx f hf H hz
  rw [← centre_eval hx f hf H hz, ← map_mul, ← eval_mul ha hb,
    Units.mul_inv, eval_one, map_one]

/-- A point root on the same sheet as its initial gate. -/
def root : ℂˣ :=
  Units.mkOfMulEqOne _ _ (inverse σ z τ hx hf H hz)

theorem root_val :
    (root σ z τ hx hf H hz : ℂ) = τ (σ x * eval σ z (radical N f : Puiseux L K)) :=
  rfl

theorem root_inv :
    (↑(root σ z τ hx hf H hz)⁻¹ : ℂ) =
      τ (eval σ z (↑(centre N hx f).root⁻¹ : Puiseux L K)) :=
  rfl

/-- Only the centre to the original power and the relative displacement
are needed to match the two specializations. -/
theorem root_pow :
    ((root σ z τ hx hf H hz ^ N : ℂˣ) : ℂ) = τ (σ (x ^ N) * (1 + eval σ z f)) := by
  have hr : Absolute σ z (radical N f : Puiseux L K) :=
    absoluteM_of_lt (H.radical hf).quote hz () ()
  have ha : Absolute σ z f := absoluteM_of_lt H.quote hz () ()
  rw [Units.val_pow_eq_pow_val, root_val, ← map_pow, mul_pow, ← eval_pow' hr,
    radical_pow hf, eval_add absolute_one ha, eval_one, map_pow]

/-- The underlying value is the evaluation of the original point series. -/
theorem root_eval :
    ((root σ z τ hx hf H hz ^ N : ℂˣ) : ℂ) =
      τ (eval σ z (HahnSeries.C (x ^ N) * (1 + f))) := by
  have ha : Absolute σ z f := absoluteM_of_lt H.quote hz () ()
  rw [root_pow, eval_mul (absolute_C _) (absolute_one.add ha),
    eval_C, eval_add absolute_one ha, eval_one]

end
end SectionConjecture.LogBound.PointRoots
