import SectionConjecture.LogBound.ArcGates.CompositeTame
import SectionConjecture.LogBound.ScalarGates.PureMid
import SectionConjecture.LogBound.ShutterMonomials.Slope

/-!
# Two changes of code on the shutter

Pocode 148–193. The two lists can overlap. The price only uses
the number of active monomials of each step separately.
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
  (e : L → ℕ+) (t : L) (θ : K) {c₂ ρ : K} (hc : c₂ ≠ 0) (hr : ρ ≠ 0)

/-- Both changes on fresh slots, through the same middle root. Each
step uses the actual list of active monomials of its code. -/
def pair : Air L K ((Λ × Fin D) × Fin E) :=
  arcPairUnit D E hζ (sheetAction_add pc (step false) i) (sheetAction_add pc (step true) i)
    (translationAction_add pc i) (mon false) (fun w => w.val i) (mon true) (fun w => w.val i)
    (twoCentre c₂ hc) (midCentre e t (2 ^ b) θ ρ hr) oneCentre

variable [NumberField K] {e}

/-- The four offsets of the physical lists, in the two directions at
each step. The mode cutoffs need not agree. -/
structure Pays (N : ℕ) [NeZero N] (c₂ ρ : K) (s : GrowthBudget K e) : Prop where
  first : ∀ v σ, arcGateCost v N (S.active (step false) i) D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ
  firstBack : ∀ v σ, arcGateCost v N (S.active (step false) i) D (10 * wild v N)
      (log ‖σ ρ⁻¹‖ + infinity v / N) (log ‖σ c₂‖) ≤ s.b v σ
  last : ∀ v σ, arcGateCost v N (S.active (step true) i) E (10 * wild v N)
      (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤ s.b v σ
  lastBack : ∀ v σ, arcGateCost v N (S.active (step true) i) E (10 * wild v N) 0
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ

/-- A common slope suffices for both lists. For the frequency cutoff
we use the nilpotence order of the shape itself. -/
theorem stored (φ : K →+* qbar) (s : GrowthBudget K e)
    (h1 : 1 + θ ≠ 0)
    (ht : ∀ v σ, 10 * wild v (2 ^ b) + log ‖σ (1 + θ)⁻¹‖ ≤ s.h v σ t)
    (hm : ∀ r w, Based (mon r w))
    {β : (v : Option Nat.Primes) → (K →+* completedAt v) → ∀ r, S.active (step r) i → ℝ}
    (H : ∀ v σ r w, Bill e v σ (s.h v σ) 0 (β v σ r w) (mon r w))
    (hp : ∀ v σ r w g, g + infinity v / (2 ^ b : ℕ) ≤ arcCentreBound (2 ^ b) c₂ ρ v σ →
      β v σ r w + w.val i * (g + infinity v / (2 ^ b : ℕ)) ≤ rootCost v (2 ^ b) S.R)
    (hb : Pays step i D E (2 ^ b) c₂ ρ s) :
    FullRows.Stored φ (s.merge s) (upU φ (pair step i pc D E hζ mon e t θ hc hr)) := by
  let τ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  exact ArcGates.Stored.arcPair D E hζ (sheetAction_add pc (step false) i)
    (sheetAction_add pc (step true) i) (translationAction_add pc i)
    (mon false) (fun w => w.val i) (mon true) (fun w => w.val i) _ _ _
    (stored_arcGateOne φ s D hζ (sheetAction_add pc (step false) i)
      (translationAction_add pc i) S.R (sheetAction_cyclicDifference pc τ hζ)
      (hm false) (fun v σ => H v σ false) hr h1 hc ht
      (fun v σ w => hp v σ false w _ (arcCentreBound_two _ _ _ v σ))
      (fun v σ w => hp v σ false w _ (arcCentreBound_mid _ _ _ v σ))
      hb.first hb.firstBack)
    (stored_arcGateTwo φ s E hζ (sheetAction_add pc (step true) i)
      (translationAction_add pc i) S.R (sheetAction_cyclicDifference pc τ hζ)
      (hm true) (fun v σ => H v σ true) hr h1 ht
      (fun v σ w => hp v σ true w _ (arcCentreBound_one _ _ _ v σ))
      (fun v σ w => hp v σ true w _ (arcCentreBound_mid _ _ _ v σ))
      hb.last hb.lastBack)

end
end SectionConjecture.LogBound.ShutterPairs
