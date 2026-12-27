import SectionConjecture.LogBound.OperandCosts.Idle
import SectionConjecture.LogBound.ArchOutput.IssuedWindow

/-!
# Transferring an installed pair to its instruction

Proof-PrescribedRows §§3–4, 6–8. A physical design can be equal to
the prescribed one without being presented in the same way. Transport
the two banks together. After registration and rounding in either
direction we recover the physical grids with all their original data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandCosts.Inside

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds OperandSheets ArchOutput RowLaws
open scoped Classical

variable {D D' : Design} {h o : ℕ} {A : Banks D h o}
    (I : Inside A) (hd : D = D')

/-- Package the actual bank and its internal copy in the index type
used by the table of placements. -/
def entry : Σ A : Banks D' h o, Inside A :=
  hd ▸ (⟨A, I⟩ : Σ A : Banks D h o, Inside A)

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}

theorem entry_fits :
    (I.entry hd).1.Fits hk b j M E ↔ A.Fits hk b j M E := by
  subst D'
  rfl

theorem entry_paid : (I.entry hd).2.Paid hk b j E ↔ I.Paid hk b j E := by
  subst D'
  rfl

variable {F H g C₁ C₂ t a : ℝ} {r : ℕ}
    {c : Cutoffs k (Flags.Amplitude.dyadic r) b j} {B : Band}

theorem entry_common :
    Common (I.entry hd).1 F H t g C₁ C₂ c ↔ Common A F H t g C₁ C₂ c := by
  subst D'
  rfl

theorem entry_arc :
    (Lead (I.entry hd).1 F B a t g C₁ C₂ c ∧
      Common (I.entry hd).2.banks F H t g C₁ C₂ c) ↔
    (Lead A F B a t g C₁ C₂ c ∧ Common I.banks F H t g C₁ C₂ c) := by
  subst D'
  rfl

variable {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (τ : LogBound.Test)
    (he : D = T.design b j ν y τ)

theorem entry_registered (p : (I.entry he).1.Fits hk b j M E) :
    (p.registered T ν y τ).block = (((I.entry_fits he).mp p).price false).block := by
  subst D
  rfl

variable {c₀ : Parameters} {δ q : ℝ} (p₀ : ℕ) [Fact p₀.Prime]
    (hδ : 0 < δ) (U V : ℝ) (hq : |q| ≤ M) (dir : Bool)
    {A : Banks D h (c₀.ordinary + c₀.privateDim)} (I : Inside A)

theorem entry_grid (p : (I.entry he).1.Fits hk b j (M + δ / (units hk b j).R) E) :
    gridRows (c := c₀) (p.registered T ν y τ) p₀ hδ U V hq dir =
      gridRows (c := c₀) (((I.entry_fits he).mp p).price false) p₀ hδ U V hq dir := by
  subst D
  rfl

/-- Deleting the terminal actions commutes with registration even
when the internal tariff uses different depths. -/
theorem entry_internal_grid (p : (I.entry he).1.Fits hk b j (M + δ / (units hk b j).R) E)
    (q₀ : (I.entry he).2.Paid hk b j E) :
    gridRows (c := c₀) ((q₀.fits p).registered T ν y τ) p₀ hδ U V hq dir =
      gridRows (c := c₀)
        ((((I.entry_paid he).mp q₀).fits ((I.entry_fits he).mp p)).price false)
          p₀ hδ U V hq dir := by
  subst D
  rfl

end
end SectionConjecture.LogBound.OperandCosts.Inside
