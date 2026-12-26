import SectionConjecture.LogBound.PriceChange.Action
import SectionConjecture.LogBound.PriceChange.Product
import SectionConjecture.LogBound.OperandLetters.AtInfinity

/-!
# Placement at infinity on the original thermal sample

Trmean 67–88 and Proof-TemplateProducts §§4–6. Evaluate both trees
in the original cells. The isometry to the auxiliary prices takes
each physical leaf to its padded template and the common input to
the doubled wire bank. The placement estimate there gives the same
error for the original trees.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit Window
open PlacementMean ArchProducts
open ScanReading (Product)

variable {ι : Type} {W : Env ι} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    (he : ∀ᶠ i in W.U, W.price i = p' i) [Sound] {X : ThermalReg W.thermalScale}

/-- Evaluation of the geodesic instruction commutes with the price change. -/
theorem cell_value {α : Type} (E : SignalTerms.Tree α) (f : α → Cell W X) :
    cell he (E.value f) = E.value (fun a => cell he (f a)) :=
  (carry E (cell_isometry he X) f _ fun _ => rfl).symm

variable [HasCellAction]

theorem cell_enter (V : X ⇝ X) (x : Cell W X) :
    cell he (V.enter x) = V.enter (W := modify W p') (cell he x) := by
  rw [ScanReading.enter_eq, cell_run]
  exact (ScanReading.enter_eq (W := modify W p') V (cell he x)).symm

include he in
/-- An identity between the actions of two gates on the original cells
holds at the auxiliary prices, since every auxiliary cell has a preimage. -/
theorem enter_congr {V U : X ⇝ X} (h : ∀ x : Cell W X, V.enter x = U.enter x)
    (y : Cell (modify W p') X) :
    V.enter (W := modify W p') y = U.enter (W := modify W p') y := by
  obtain ⟨x, hx⟩ := (equiv he X).surjective y
  change cell he x = y at hx
  rw [← hx, ← cell_enter, ← cell_enter, h]

theorem cell_amp (x : Cell W X) (n : ℕ) : cell he (amp x n) = amp (cell he x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cell he (amp x n ⊠ amp x n) = amp (cell he x) n ⊠ amp (cell he x) n
    rw [cell_pack, ih]

theorem cell_padded (Y : ThermalReg W.thermalScale) (x : Cell W X) (n : ℕ) :
    cell he (cellO W Y ⊠ (x ⊠ amp (cellO W X) n)) =
      cellO (modify W p') Y ⊠ (cell he x ⊠ amp (cellO (modify W p') X) n) := by
  rw [cell_pack, cell_pack, cell_amp, cell_origin, cell_origin]

variable [HasInterchange]

theorem cell_passive (Y : ThermalReg W.thermalScale) (G : Product (modify W p') X) :
    cell he ((Product.origin W Y).prod (pullProduct he G)).x =
      ((Product.origin (modify W p') Y).prod G).x := by
  change cell he (cellO W Y ⊠ (pullProduct he G).x) = cellO (modify W p') Y ⊠ G.x
  rw [cell_pack, cell_origin, cell_pullProduct]

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The two placement comparisons for the original leaf inputs.
Only their images under the change of prices use the GHZ system. -/
theorem at_infinity (G : GHZ.System (modify W p')) (hx : X.Warm) (B : OperandLetters.Design)
    (D : ∀ ℓ, Fin (B.g ℓ) → ThermalReg W.thermalScale) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i) {τ : ℝ} (hτ : 0 ≤ τ)
    (U : B.I ⊕ B.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      (beltP P m ◇ (X ◇ ampR X B.q) ⇝ beltP P m ◇ (X ◇ ampR X B.q)))
    (hV : ∀ ci (z : Cell W (beltP P m ◇ (X ◇ ampR X B.q))), (V ci).enter z =
      (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) B.q ci).enter z)
    (y : B.I ⊕ B.J → Cell W X)
    (hy : ∀ ℓ, cell he (y ℓ) =
      run (MatrixIso.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
        (templates G (D ℓ) fun j => (B.θ ℓ j : ℝ) * τ)) (e : Bool) :
    dist ((B.pair.tree e).value fun a =>
        (B.copies idG V a).enter ((Product.origin W (beltP P m)).prod
          (pullProduct he (both G hx 0 τ B.q))).x)
      ((B.E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠ (y ℓ ⊠ amp (cellO W X) B.q))) ≤
      √(X.rate * τ ^ 2 / 2 ^ B.q) := by
  rw [← cell_dist he, cell_value, cell_value]
  simp only [cell_enter, cell_passive, cell_padded, hy]
  exact OperandLetters.at_infinity G hx B D hD c φ hτ U V
    (fun ci => enter_congr he (hV ci)) e

end
end SectionConjecture.LogBound.PriceChange
