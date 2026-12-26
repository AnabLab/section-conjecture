import SectionConjecture.LogBound.ShutterPairs.RootBills

/-!
# The two changes at the chosen place

Pocode 148–193. Use the same shutter root at the join, and order
the two tapped slots by the second cutoff followed by the first.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterPairs

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ScalarGates FullRows ArcGates
open Equiv (Perm)
open scoped Classical

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [CharZero K]
  {S : Shape} (step : Bool → S.Code) (i : S.Q) {b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod (2 ^ b)) →* Perm Λ)
  (D E : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ b))
  (mon : ∀ s, S.active (step s) i → Puiseux L K)
  {t : L} {θ : K} {c₂ ρ : K} (hc : c₂ ≠ 0) (hr : ρ ≠ 0)
open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor TorusActions
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)

variable {p : Nat.Primes} (σ : K →+* completedAt (some p)) (z : L → completedAt (some p))
  (τ : completedAt (some p) →+* ℂ)
  [HasFullValueGroup]

/-- Collection in both directions in the tapped order on the two slots. -/
def Returns (U : Air L K ((Λ × Fin D) × Fin E)) : Prop :=
  Collected (IntegralFrames.action pc (step false) i)
    (((evalM σ z (U : Matrix ((Λ × Fin D) × Fin E) _ (Puiseux L K))).map τ).reindex
      (pairOrder Λ D E) (pairOrder Λ D E)) ∧
  Collected (IntegralFrames.action pc (step false) i)
    (((evalM σ z (↑U⁻¹ : Matrix ((Λ × Fin D) × Fin E) _ (Puiseux L K))).map τ).reindex
      (pairOrder Λ D E) (pairOrder Λ D E))

variable {e : Option L → ℕ+} {h : Option L → ℝ}

/-- With the marked values aligned at the first endpoint, the pair and
its inverse are collected over the returns of the first code. The
middle sheet is determined by evaluation of the time root. -/
theorem returns (hw : wild (some p) (2 ^ b) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (odd : ν (2 : ℂ) = 1) (h₂ : c₂ ^ (2 ^ b) = 2) (hρ : ρ ^ (2 ^ b) = 1 + θ)
    (hθ : ‖σ θ‖ < 1) (hzt : z t ^ (e (some t) : ℕ) = σ θ)
    (hh : 0 ≤ h) (hz : ∀ j, ‖z j‖ < rad (fun j => e (some j)) (fun j => h (some j)) j)
    (hm : ∀ s w, Based (mon s w))
    {β : ∀ s, S.active (step s) i → ℝ}
    (H : ∀ s w, Bill (fun j => e (some j)) (some p) σ (fun j => h (some j)) 0
      (β s w) (mon s w) ∧ β s w ≤ 0)
    {x : S.Q → ℂˣ} (a : TorusActions.Endpoint (2 ^ b) x) (two : (x i : ℂ) = 2)
    (hζa : τ (σ ζ) = a.ζ) (hra : τ (σ c₂) = a.r i)
    (hma : ∀ s w, τ (eval σ z (mon s w)) =
      monoEval w.val (Function.update (fun j => (a.r j : ℂ)) i 1)) :
    Returns step i pc D E σ z τ
      (pair step i pc D E hζ mon (fun j => e (some j)) t θ hc hr) := by
  have hp := two_bill (e := fun j => e (some j)) (h := fun j => h (some j)) hc
    (two_norm (σ := σ) τ hν odd h₂)
  have hm' := middle_bill (e := fun j => e (some j)) (h := fun j => h (some j))
    hr hρ hθ hw (hh (some t))
  have hq := bill_oneCentre (σ := σ) (h := fun j => h (some j)) (fun j => e (some j))
  have hcst (s) (w : S.active (step s) i) :
      β s w + w.val i * (0 + infinity (some p) / (2 ^ b : ℕ)) ≤ rootCost (some p) (2 ^ b) S.R := by
    simpa only [infinity_of_wild hw, rootCost_of_wild hw, zero_div, zero_add, mul_zero,
      add_zero] using (H s w).2
  exact collected_arcPair_of_bill (e := e) (h := h) (z := z) (p := twoCentre c₂ hc)
    (e₀ := fun j => e (some j)) (t := t) (mon₁ := mon false) (mon₂ := mon true)
    (deg₁ := fun w => w.val i) (deg₂ := fun w => w.val i) (β₁ := β false) (β₂ := β true)
    τ pc hw hν odd a two D E hζ S.R hr hρ hzt (hm false) (fun _ => rfl) (hm true)
    (fun _ => rfl) (fun w => (H false w).1) (fun w => (H true w).1) hp.1 hp.2 hm'.1 hm'.2
    hq.1 hq.2 (hcst false) (hcst false) (hcst true) (hcst true)
    (by rw [hw, mul_zero]; exact div_nonneg (hh none) (Nat.cast_nonneg _)) hz hζa
    (by rw [eval_two]; exact hra) (hma false) (hma true)

end
end SectionConjecture.LogBound.ShutterPairs
