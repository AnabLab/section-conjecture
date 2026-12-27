import SectionConjecture.LogBound.OperandLetters.Copies

/-!
# The issued template pair at infinity

Trmean 67–88 and Proof-TemplateProducts §§4–6. Apply the placement
estimate to the very gates of the marked alphabet. The clipping
gate is the identity even for a moving leaf.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Window
open PlacementMean ArchProducts
open ScanReading (Product)

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm) {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (B : Design)

/-- Placement error of either issued operand, before the last gates. -/
theorem at_infinity
    (D : ∀ ℓ, Fin (B.g ℓ) → ThermalReg W.thermalScale) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i) {τ : ℝ} (hτ : 0 ≤ τ)
    (U : B.I ⊕ B.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      (beltP P m ◇ (X ◇ ampR X B.q) ⇝ beltP P m ◇ (X ◇ ampR X B.q)))
    (hV : ∀ ci z, (V ci).enter z =
      (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) B.q ci).enter z) (e : Bool) :
    dist ((B.pair.tree e).value fun a =>
        (B.copies idG V a).enter ((Product.origin W (beltP P m)).prod (both T hx 0 τ B.q)).x)
      ((B.E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠
          (run (MatrixIso.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
            (templates T (D ℓ) fun j => (B.θ ℓ j : ℝ) * τ) ⊠ amp (cellO W X) B.q))) ≤
      √(X.rate * τ ^ 2 / 2 ^ B.q) := by
  rw [B.copies_value idG V (fun g =>
    g.enter ((Product.origin W (beltP P m)).prod (both T hx 0 τ B.q)).x) e]
  exact ArchProducts.templates_pair T hx B.placed B.E B.θ B.half B.placed_tree
    D hD c φ hτ U V hV e

end
end SectionConjecture.LogBound.OperandLetters
