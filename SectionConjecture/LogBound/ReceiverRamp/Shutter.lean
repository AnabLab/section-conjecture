import SectionConjecture.LogBound.ShutterPairs.Collection

/-!
# Smallness at the two physical shutter values

Pocode 148–193 and Proof-ScalarJunction. The stationary terms
are based and have nonpositive offset at the chosen prime.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverRamp

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ShutterPairs ScalarGates ArcGates TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor TorusActions
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {S : Shape} {b : ℕ}
  {p : Nat.Primes} {σ : K →+* completedAt (some p)} {z : L → completedAt (some p)}
  (τ : completedAt (some p) →+* ℂ) [HasFullValueGroup]

theorem small_shutter {e : L → ℕ+} {h : L → ℝ} {i : S.Q} {c : S.Code}
    (hw : wild (some p) (2 ^ b) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hz : ∀ j, ‖z j‖ < rad e h j)
    {mon : S.active c i → Puiseux L K} (hm : ∀ w, Based (mon w))
    {β : S.active c i → ℝ} (H : ∀ w, Bill e (some p) σ h 0 (β w) (mon w) ∧ β w ≤ 0)
    {x : S.Q → ℂˣ} (a : TorusActions.Endpoint (2 ^ b) x)
    (hma : ∀ w, τ (eval σ z (mon w)) =
      monoEval w.val (Function.update (fun j => (a.r j : ℂ)) i 1))
    (r : ArcCentre L K) (Hr : Bill e (some p) σ h 0 0 (r.root : Puiseux L K))
    (hr : τ (eval σ z r.root) = a.r i) : Small ν c i x := by
  have hβ (w : S.active c i) :
      β w + w.val i * (0 + infinity (some p) / (2 ^ b : ℕ)) ≤ rootCost (some p) (2 ^ b) S.R := by
    simpa only [infinity_of_wild hw, rootCost_of_wild hw, zero_div, zero_add, mul_zero,
      add_zero] using (H w).2
  exact small_of_bill (e := fun o => o.elim 1 e) (h := fun o => o.elim 0 h)
    (deg := fun w => w.val i) τ hw hν ultrametric S.R
    (fun w => (hm w).mul (r.aground.pow _)) (fun w => (H w).1) Hr hβ
    (fun _ => rfl) hz a hr hma

/-- Closing the shutter leaves every stationary monomial and
its price unchanged, for either correction code. -/
theorem small_closed {e : L → ℕ+} {h : L → ℝ} {i : S.Q} {c : S.Code}
    (hw : wild (some p) (2 ^ b) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hz : ∀ j, ‖z j‖ < rad e h j)
    {mon : S.active c i → Puiseux L K} (hm : ∀ w, Based (mon w))
    {β : S.active c i → ℝ} (H : ∀ w, Bill e (some p) σ h 0 (β w) (mon w) ∧ β w ≤ 0)
    {x : S.Q → ℂˣ} (a : TorusActions.Endpoint (2 ^ b) x)
    (hma : ∀ w, τ (eval σ z (mon w)) =
      monoEval w.val (Function.update (fun j => (a.r j : ℂ)) i 1)) :
    Small ν c i (Function.update x i 1) := by
  refine small_shutter τ hw hν hz hm H (middleRoute a i 1 (one_pow _)).right ?_
    oneCentre (bill_oneCentre e).1 ?_
  · intro w
    rw [update_middleRoute_right]
    exact hma w
  · rw [eval_oneCentre_root, map_one, middleRoute_right_r_self, Units.val_one]

end
end SectionConjecture.LogBound.ReceiverRamp
