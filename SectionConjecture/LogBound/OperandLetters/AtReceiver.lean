import SectionConjecture.LogBound.OperandLetters.AtInfinity
import SectionConjecture.LogBound.MarkedWindows.TemplateTransport

/-!
# The issued template pair at the receiver

Proof-TemplateProducts §§5–6 and trmean 74–81, 86–88. Carry the
template calculation to the active register by the specified port
bijection and read it at the atoms of the same instruction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter PlacementMean ValuedProducts
open Schanuel.Window (belt)
open TapTemplates (row)

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] (B : Design)

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

local instance (Y : Reg ι) : Schanuel.CAT.Space (ValuedOriginComponent W₀ ((belt P m).prod Y)) :=
  Presentation.instSpaceValuedOriginComponent

/-- Placement error of the issued terms on the reindexed common product. -/
theorem at_receiver (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (D : ∀ ℓ, Fin (B.g ℓ) → Safe (b.frost k)) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, AddCommGroup (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    {Y : Reg ι} (π : ∀ i, (X ◇ ampR X B.q).toReg i ≃ Y i)
    (U : B.I ⊕ B.J → ValuedAction.Gate W₀ ((belt P m).prod Y))
    (V : (B.I ⊕ B.J) × Option (Slot B.q × List Bool) →
      ValuedAction.Gate W₀ ((belt P m).prod Y))
    (hV : ∀ ci z, (V ci).act z = (U ci.1).act (((ValuedAction.Gate.perm W₀ Y fun i =>
      (π i).permCongr (expansionPorts (shearPorts (φ ci.1) (c ci.1)) B.q ci.2 i)).passive
        (belt P m)).act z))
    (kG : ((both s p X 0 τ B.q).reindex π).Plays) (e : Bool) :
    dist ((B.pair.tree e).value fun a =>
        (B.copies (ValuedAction.Gate.identity _ _) V a).act (Product.repeatOn (belt P m) kG))
      ((B.E e).value fun ℓ => (U ℓ).act (SmallSpaces.reindex s p _ _
        (fun i => (Equiv.refl _).prodCongr (π i))
        (hallO C₀ ((belt P m).safe (b.frost k)) ⊠
          (run (AdmissibleGate.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
            (templates C₀ (D ℓ) fun j => (B.θ ℓ j : ℝ) * τ) ⊠ amp (hallO C₀ X) B.q)).point)) ≤
      √(X.rate * τ ^ 2 / 2 ^ B.q) := by
  rw [B.copies_value (ValuedAction.Gate.identity _ _) V
    (fun g => g.act (Product.repeatOn (belt P m) kG)) e]
  exact ValuedProducts.templates_pair_reindex s p l w hx hτ B.placed B.E B.θ B.half
    B.placed_tree D hD c φ π U V hV kG e

end
end SectionConjecture.LogBound.OperandLetters
