import SectionConjecture.LogBound.OperandSheets.Placement

/-!
# The rows before and after the two last actions

Trmean 190–222, 239–323 and Proof-PrescribedRows §2. The two
H sheets have the same internal data and fills. Omitting the two
last actions replaces them both by the identity on the same ports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K]

variable {D : Design} {X : Type} [Fintype X] {B : Scored.Bank X}

/-- Data of a marked window independent of the calibrated signal,
sign, threshold and order. -/
structure Window (D : Design) (B : Scored.Bank X) (L K : Type)
    [Fintype L] [Field K] [NumberField K] where
  placement : Placement D B.W.gen.portLayout L K
  last : Bool → (Block B.W.gen.portLayout L K)ˣ
  present : Set B.Leg
  future : Set B.Leg
  disjoint : Disjoint present future

namespace Window

variable (W : Window D B L K)

/-- The copy used for H before either last gate. -/
def internal : Window D B L K := { W with last := fun _ => 1 }

variable (R : ℝ) (dir : Bool)

/-- Both terms and their unshifted fill radii in the requested order. -/
def sheet :
    SheetRow B (D.pair.term R dir) (D.pair.term R (!dir)) L K where
  point := W.placement.point
  perm := W.placement.ref
  first := W.last dir
  second := W.last (!dir)
  present := W.present
  future := W.future
  hY := ⟨B.anchor, B.anchor.property⟩
  C₁ := D.pair.radius R dir
  C₂ := D.pair.radius R (!dir)

theorem internal_point : (W.internal.sheet R dir).point = (W.sheet R dir).point := rfl

theorem internal_perm : (W.internal.sheet R dir).perm = (W.sheet R dir).perm := rfl

theorem internal_last :
    (W.internal.sheet R dir).first = 1 ∧ (W.internal.sheet R dir).second = 1 :=
  ⟨rfl, rfl⟩

theorem internal_fills :
    (W.internal.sheet R dir).C₁ = (W.sheet R dir).C₁ ∧
      (W.internal.sheet R dir).C₂ = (W.sheet R dir).C₂ := ⟨rfl, rfl⟩

variable {e : L → ℕ+} (s : GrowthBudget K e)

/-- The only costs required of the motion data of one window. -/
structure Paid : Prop where
  motion : ∀ i, s.Carries (W.placement.motion i)
  last : ∀ b, s.Carries (W.last b)

theorem paid_internal (h : ∀ i, s.Carries (W.placement.motion i)) :
    W.internal.Paid s :=
  ⟨h, fun _ => s.carries_one⟩

theorem paid_point (h : W.Paid s) (i : Address D.I D.q) :
    s.Carries ((W.sheet R dir).point i) :=
  W.placement.carries_point h.motion i

end Window

end
end SectionConjecture.LogBound.OperandSheets
