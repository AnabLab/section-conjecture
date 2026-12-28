import SectionConjecture.LogBound.OperandSheets.Orders

/-!
# Pricing the entire repriced bank on a stable window

Trchoice 371–425. A layout computed at the raw packet length is also
used at the length of each successful cell. The two presentations can
have different types, even though their terms and blocks coincide.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples

variable {D : Design} {h o : ℕ}

namespace Banks.Fits

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
    {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A : Banks (T.design b j ν y t) h o} (a : A.Fits hk b j M E)

/-- Recover the physical lead block from its original registration.
Use `reset_on_packet` for the comparison with the raw bank. The second
identification states which arithmetic bank the packet actually issued. -/
theorem registered_physical {L : ℕ} {M' : ℝ}
    {raw : Banks D h o} {physical : Banks D L o}
    (design : D = T.design b j ν y t) (len : h = L) (margin : M = M')
    (installed : HEq raw A) (issued : HEq physical raw) :
    ∃ paid : physical.Fits hk b j M' E,
      HEq (a.registered T ν y t).block (paid.price false).block := by
  subst D L M'
  obtain rfl := eq_of_heq installed
  obtain rfl := eq_of_heq issued
  exact ⟨a, HEq.rfl⟩

end Banks.Fits
end
end SectionConjecture.LogBound.OperandSheets
