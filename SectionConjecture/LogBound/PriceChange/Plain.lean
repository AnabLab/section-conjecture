import SectionConjecture.LogBound.PriceChange.Control
import SectionConjecture.LogBound.FullRows.ReceiverReading
import SectionConjecture.LogBound.ValuedProducts.Padding
import SectionConjecture.LogBound.WindowReindex.Transport

/-!
# Port numbering of the padded wire banks

Proof-TemplateProducts §§4–6. Each new slot has an identity wire.
Keep the product numbering on the two active registers and on the belt.
A change of prices leaves this numbering intact. At the receiver the
active rows are transported back by the inverse register equivalence.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.Window
open scoped Classical

namespace ArchProducts

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm)

/-- Read the first wire and then each additional block of unused slots. -/
def bankLeg (t : ℝ) (i : ι) : (n : ℕ) →
    (ampR X n) i ≃ ((bank T hx t n).wire i).gen.portLayout.port
  | 0 => Equiv.refl _
  | n+1 => (bankLeg t i n).prodCongr (Equiv.refl _)

theorem plain_bank (t : ℝ) (i : ι) (n : ℕ) :
    ((bank T hx t n).wire i).Plain (bankLeg T hx t i n) := by
  induction n with
  | zero => exact Scored.Wire.plain_atom _ _
  | succ n ih => exact ih.prod (Scored.Wire.plain_atom _ _)

/-- Port numbering of the pair before adjoining the belt. -/
def bothLeg (a t : ℝ) (n : ℕ) (i : ι) :
    (X ◇ ampR X n) i ≃ ((both T hx a t n).wire i).gen.portLayout.port :=
  (Equiv.refl _).prodCongr (bankLeg T hx t i n)

theorem plain_both (a t : ℝ) (n : ℕ) (i : ι) :
    ((both T hx a t n).wire i).Plain (bothLeg T hx a t n i) :=
  (Scored.Wire.plain_atom _ _).prod (plain_bank T hx t i n)

end ArchProducts

namespace ValuedProducts

open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter
open scoped ValuedScan

variable [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    (X : Safe (b.frost k))

/-- The same product order on the valued bank. -/
def bankLeg (t : ℝ) (i : ι) : (n : ℕ) →
    (ampR X n) i ≃ ((bank s p X t n).wire i).gen.portLayout.port
  | 0 => Equiv.refl _
  | n+1 => (bankLeg t i n).prodCongr (Equiv.refl _)

theorem plain_bank (t : ℝ) (i : ι) (n : ℕ) :
    ((bank s p X t n).wire i).Plain (bankLeg s p X t i n) := by
  induction n with
  | zero => exact Scored.Wire.plain_atom _ _
  | succ n ih => exact ih.prod (Scored.Wire.plain_atom _ _)

/-- Port numbering of the valued pair before reindexing. -/
def bothLeg (a t : ℝ) (n : ℕ) (i : ι) :
    (X ◇ ampR X n) i ≃ ((both s p X a t n).wire i).gen.portLayout.port :=
  (Equiv.refl _).prodCongr (bankLeg s p X t i n)

theorem plain_both (a t : ℝ) (n : ℕ) (i : ι) :
    ((both s p X a t n).wire i).Plain (bothLeg s p X a t n i) :=
  (Scored.Wire.plain_atom _ _).prod (plain_bank s p X t i n)

variable {Y : Reg ι} (a t : ℝ) (n : ℕ) (π : ∀ i, (X ◇ ampR X n).toReg i ≃ Y i)

/-- Reindexing moves the rows and leaves the ports in their original order. -/
def reindexedLeg (i : ι) :
    Y i ≃ (((both s p X a t n).reindex π).wire i).gen.portLayout.port :=
  (π i).symm.trans (bothLeg s p X a t n i)

theorem plain_reindex (i : ι) :
    (((both s p X a t n).reindex π).wire i).Plain (reindexedLeg s p X a t n π i) :=
  (plain_both s p X a t n i).reindex (π i).symm

end ValuedProducts

namespace FullRows

open PadicSchanuel.LocalWeights

/-- Adjoining the origin belt to a plain product gives the numbering used
by the receiver, before any gates or row data are selected. -/
theorem plain_receiverLeg [HasFullValueGroup] {W : ValuedEnvironment ℕ}
    {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)] {Y : Reg ℕ}
    (F : ValuedReading.Product W Y) (r : ∀ i, Y i ≃ (F.wire i).gen.portLayout.port)
    (h : ∀ i, (F.wire i).Plain (r i)) (i : ℕ) :
    ((receiverProduct (P := P) (m := m) F).bank i).W.Plain
      (receiverLeg (P := P) (m := m) F r i) :=
  (Scored.Wire.plain_atom _ _).prod (h i)

end FullRows

namespace ValuedProducts

open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter FullRows
open scoped ValuedScan

/-- On a receiver bank only the active rows are reindexed. -/
theorem plain_receiver [HasFullValueGroup] {b : ChargeScale ℕ} {k : DenseValueField}
    {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    (s : ℕ → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i)) (X : Safe (b.frost k))
    (a t : ℝ) (n : ℕ) {Y : Reg ℕ} (π : ∀ i, (X ◇ ampR X n).toReg i ≃ Y i) (i : ℕ) :
    let F := (both s p X a t n).reindex π
    ((receiverProduct (P := P) (m := m) F).bank i).W.Plain
      (receiverLeg (P := P) (m := m) F (reindexedLeg s p X a t n π) i) :=
  plain_receiverLeg (P := P) (m := m) _ _ (plain_reindex s p X a t n π) i

end ValuedProducts

namespace PriceChange

open ArchProducts

section Belt

variable {ι : Type} {W : Env ι} [Presentation.Sound] [HasCellAction] [HasInterchange]
    {X : ThermalReg W.thermalScale} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- Pulling the pair back to the original prices preserves all wires.
The origin belt contributes the identity to the port numbering. -/
theorem plain_pull_belt (he : ∀ᶠ i in W.U, W.price i = p' i)
    (G : GHZ.System (modify W p')) (hx : X.Warm) (a t : ℝ) (n : ℕ) (i : ι) :
    (((ScanReading.Product.origin W (beltP P m)).prod
      (pullProduct he (both G hx a t n))).bank i).W.Plain
        ((Equiv.refl _).prodCongr (bothLeg G hx a t n i)) :=
  (Scored.Wire.plain_atom _ _).prod (plain_both G hx a t n i)

end Belt

open OAI.Analysis.Harmonic CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet

local instance plainSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    (B : OperandLetters.Design) {X : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ X ⇝ beltP P c.w.m ◇ X)
    {p' : ∀ i, ThermalPrice.Thermal (c.F.W.t i)}
    (he : ∀ᶠ i in c.F.W.U, c.F.W.price i = p' i) (G : GHZ.System (modify c.F.W p'))
    (hw : X.Warm) (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (τ : ℝ) {R : ℝ} (hR : 0 < R)

/-- The port equivalence for both orders of the physical instruction. -/
abbrev physicalLeg (i : c.ι) :
    (belt P c.w.m) i × (X ◇ ampR X B.q).toReg i ≃
      ((physicalCode (c := c) B g he G hw D cf π τ hR).bank i).Leg :=
  (Equiv.refl _).prodCongr (bothLeg G hw 0 τ B.q i)

theorem plain_physicalCode (i : c.ι) :
    ((physicalCode (c := c) B g he G hw D cf π τ hR).bank i).W.Plain
      (physicalLeg (c := c) B g he G hw D cf π τ hR i) :=
  plain_pull_belt (P := P) (m := c.w.m) he G hw 0 τ B.q i

end PriceChange

end
end SectionConjecture.LogBound
