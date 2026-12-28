import SectionConjecture.LogBound.OperandCosts.Depths

/-!
# Fitted banks on an equal design

Trmean 190–222. A bank compiled on the pair design of its templates is put on the
prescribed design of the instruction table by an explicit equality of designs. The
bank, its payment and its depth estimate are unchanged. Compare `BeltRows.atDesign`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandCosts

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open OperandLetters OperandSheets PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds

variable {D₀ D₁ : Design} {h o m : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}

/-- Put a fitted bank on an equal design, keeping its payment. -/
def onDesign (hd : D₀ = D₁) (x : {A : Banks D₀ h o // A.Fits hk b j M E}) :
    {A : Banks D₁ h o // A.Fits hk b j M E} := by
  cases hd
  exact x

/-- The bank on the new design is the original one. -/
theorem onDesign_heq (hd : D₀ = D₁) (x : {A : Banks D₀ h o // A.Fits hk b j M E}) :
    HEq (onDesign hd x).val x.val := by
  cases hd
  rfl

/-- The ordinary depth estimate survives the identification of the design. -/
theorem onDesign_common (hd : D₀ = D₁) (x : {A : Banks D₀ h o // A.Fits hk b j M E})
    {F H s g C₁ C₂ : ℝ} {c : Cutoffs k (Flags.Amplitude.dyadic m) b j} :
    Common (onDesign hd x).val F H s g C₁ C₂ c ↔ Common x.val F H s g C₁ C₂ c := by
  cases hd
  rfl

end SectionConjecture.LogBound.OperandCosts
end
