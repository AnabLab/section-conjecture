import SectionConjecture.LogBound.PriceChange.AtInfinity
import SectionConjecture.LogBound.OperandSheets.Placement

/-!
# Letters read from the issued number field units

Proof-TemplateProducts §§4–6. Evaluate the actual placement including
the separate base atom and the shears belonging to each address.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Schanuel Presentation Circuit ShiftedLattice Window
open PlacementMean ArchProducts OperandLetters OperandSheets
open scoped Classical

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (D : Design) (A : ∀ l, Fin (D.g l) → ThermalReg W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, X i ≃ ∀ j, A l j i)
    (U : D.I ⊕ D.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    {J K : Type} [Fintype J] [Field K] [NumberField K]
    (M : ι → PortLayout) (a : ∀ i, Placement D (M i) J K)
    (p : ι → Port J K .arch)
    (rel : ∀ i, (beltP P m ◇ (X ◇ ampR X D.q)) i ≃ (M i).port)

local notation "V" => templatesGate U (fun l => shearGate (π l) (cf l)) D.q

/-- Evaluate each letter in the alphabet of the issued pair. The unused
clipping atom is the identity even when the leaf gate is nontrivial. -/
theorem copies_eval
    (ha : ∀ l, ∀ᶠ i in W.U, (p i).Absolute ((a i).leaf l).val)
    (he : ∀ l, ∀ᶠ i in W.U,
      (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG :
          beltP P m ◇ (X ◇ ampR X D.q) ⇝ _).mat i =
        ((p i).evalM ((a i).leaf l).val).submatrix (rel i) (rel i))
    (hp : ∀ l r, ∀ᶠ i in W.U, (a i).prep l r =
      (rel i).permCongr (templatesPorts π cf D.q (l, some r) i)) :
    ∀ b, ∀ᶠ i in W.U, (D.copies idG (V) b).mat i =
      ((p i).evalM ((a i).gates b).val).submatrix (rel i) (rel i) := by
  have h (l : D.I ⊕ D.J) (r : Slot D.q × List Bool) :
      ∀ᶠ i in W.U, ((V) (l, some r)).mat i =
        ((p i).evalM ((a i).gates (letter (l, some r))).val).submatrix (rel i) (rel i) := by
    have ev := templatesGate_evaluated (W := W) (P' := fun i => (M i).port)
      U π cf D.q p rel (fun l i => (a i).leaf l) ha he (l, some r)
    filter_upwards [hp l r, ev] with i hi hi'
    rw [Placement.placed, hi]
    exact hi'
  rintro (⟨j, r⟩ | ⟨j, r⟩ | _)
  · exact h (.inl j) r
  · exact h (.inr j) r
  · exact .of_forall (FullRows.evaluated_one (W := W) (P' := fun i => (M i).port) p rel)

end
end SectionConjecture.LogBound.PriceChange
